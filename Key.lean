import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.OfMap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A counterexample to Deng, Schneider and Sivan (NeurIPS 2019), Conjecture 10.
Time is unnormalized. A segment carries a nonnegative amount of each pure row.
State coordinates are shortfalls from the largest cumulative learner payoff. -/

namespace Revisit

inductive Col | A | B | C | D | E deriving DecidableEq
open Col
instance : Fintype Col := ⟨{A,B,C,D,E}, by intro i; cases i <;> simp⟩
inductive Row | X | U | Y | V | pos (j : Col) | neg (j : Col)
  deriving Fintype, DecidableEq
open Row
abbrev State := Col → ℝ
def unit (i : Col) : State := fun j => if j = i then 1 else 0

def pay : Row → State
  | X => unit D - unit C
  | U => unit C - unit E
  | Y => unit E - unit B
  | V => unit B - unit D
  | pos i => unit i
  | neg i => -unit i

def wins : Row → Col → Bool
  | X, A | U, B | Y, A | V, C => true
  | _, _ => false

theorem strict (i j : Col) (h : j ≠ i) : pay (pos i) j < pay (pos i) i := by
  simp [pay, unit, h]

theorem spans (s : State) : ∃ a b : Col → ℝ, (∀ i, 0 ≤ a i ∧ 0 ≤ b i) ∧
    ∀ j, s j = ∑ i, (a i * pay (pos i) j + b i * pay (neg i) j) := by
  refine ⟨fun i => max (s i) 0, fun i => max (-s i) 0,
    fun _ => ⟨le_max_right _ _, le_max_right _ _⟩, fun j => ?_⟩
  rw [Finset.sum_eq_single j]
  · simp only [pay, unit, ite_true, Pi.neg_apply, mul_one, mul_neg]
    rcases le_total (s j) 0 with h|h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · intro i _ h
    simp [pay, unit, Ne.symm h]
  · simp

structure Mix where
  i : Col
  w : Row → ℝ
  nn : ∀ r, 0 ≤ w r

namespace Mix
def mass (m : Mix) (r : Row) := if wins r m.i then m.w r else 0
def loss (m : Mix) := ∑ r, if wins r m.i then 0 else m.w r
def score (m : Mix) := m.mass X + m.mass U + m.mass Y + m.mass V
def Valid (m : Mix) (s t : State) : Prop :=
  (∀ j, 0 ≤ s j) ∧ (∀ j, 0 ≤ t j) ∧ s m.i = 0 ∧ t m.i = 0 ∧
    ∀ j, t j = s j + ∑ r, m.w r * (pay r m.i - pay r j)

theorem nonneg (m : Mix) : 0 ≤ m.loss :=
  Finset.sum_nonneg fun r _ => by split; exact le_rfl; exact m.nn r
theorem mass_nn (m : Mix) (r : Row) : 0 ≤ m.mass r := by
  unfold mass; split; exact m.nn r; exact le_rfl

theorem accounting (m : Mix) : m.score + m.loss = ∑ r, m.w r := by
  have e : m.score = ∑ r, m.mass r := by
    let f : Finset Row := {X,U,Y,V}
    have g : ∑ r ∈ f, m.mass r = ∑ r, m.mass r := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      cases r <;> simp_all [f, mass, wins]
    rw [← g]
    simp [f, score, add_assoc]
  rw [e, loss, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  unfold mass
  split <;> simp

def ideal (m : Mix) (j : Col) :=
  ∑ r, m.mass r * (-pay r j)

theorem ideal_formula (m : Mix) (j : Col) :
    m.ideal j = m.mass X * (-pay X j) + m.mass U * (-pay U j) +
      m.mass Y * (-pay Y j) + m.mass V * (-pay V j) := by
  let f : Finset Row := {X,U,Y,V}
  have g : ∑ r ∈ f, m.mass r * (-pay r j) = m.ideal j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    cases r <;> simp_all [f, mass, wins]
  rw [← g]
  simp [f]; ring

theorem noise {m : Mix} {s t : State} (v : m.Valid s t) (j : Col) :
    |t j - s j - m.ideal j| ≤ 2 * m.loss := by
  rw [v.2.2.2.2 j, add_sub_cancel_left, ideal, ← Finset.sum_sub_distrib, loss,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro r _
  unfold mass
  split
  next h =>
    have hz : pay r m.i = 0 := by
      revert h; generalize m.i = i
      cases r <;> cases i <;> simp [wins, pay, unit]
    simp [hz]
  next =>
    have bound : |pay r m.i - pay r j| ≤ 2 := by
      have a (k : Col) : |pay r k| ≤ 1 := by
        cases r <;> simp [pay, unit] <;> split_ifs <;> norm_num
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (a m.i)).1, (abs_le.mp (a m.i)).2,
        (abs_le.mp (a j)).1, (abs_le.mp (a j)).2]
    rw [zero_mul, sub_zero, abs_mul, abs_of_nonneg (m.nn r), mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left bound (m.nn r)
end Mix

structure Cap (s t : State) (x b y c h : ℝ) : Prop where
  nn : 0 ≤ h
  lB : s B + y - c - 2*h ≤ t B
  uB : t B ≤ s B + y - c + 2*h
  lC : s C + x - b - 2*h ≤ t C
  uC : t C ≤ s C + x - b + 2*h
  uD : t D ≤ s D + c - x + 2*h
  uE : t E ≤ s E + b - y + 2*h

variable {s t u v : State} {m : Mix} {b c h x y : ℝ}

theorem cap (a : m.Valid s t) :
    Cap s t (m.mass X) (m.mass U) (m.mass Y) (m.mass V) m.loss := by
  have eq (j : Col) := abs_le.mp (Mix.noise a j)
  have ib := eq B
  have ic := eq C
  have id' := eq D
  have ie := eq E
  simp [Mix.ideal_formula, pay, unit] at ib ic id' ie
  refine ⟨m.nonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [ib,ic,id',ie]

/-- Arbitrarily many mixed steps, none labeled A. -/
inductive Outside : State → State → ℝ → ℝ → ℝ → Prop
  | nil (s : State) (sn : ∀ j, 0 ≤ s j) : Outside s s 0 0 0
  | cons {s u t : State} {b c h : ℝ} (m : Mix) (a : m.Valid s u) (i : m.i ≠ A)
      (rest : Outside u t b c h) :
      Outside s t (m.mass U + b) (m.mass V + c) (m.loss + h)

theorem outsideCap (p : Outside s t b c h) : Cap s t 0 b 0 c h := by
  induction p with
  | nil => constructor <;> linarith
  | cons m a i _ ih =>
    have k := cap a
    have hx : m.mass X = 0 := by unfold Mix.mass; cases he : m.i <;> simp_all [wins]
    have hy : m.mass Y = 0 := by unfold Mix.mass; cases he : m.i <;> simp_all [wins]
    rw [hx,hy] at k
    obtain ⟨_,_,_,_,_,_,_⟩ := k
    obtain ⟨_,_,_,_,_,_,_⟩ := ih
    constructor <;> linarith

theorem endpoints (p : Outside s t b c h) : (∀ j, 0 ≤ s j) ∧ ∀ j, 0 ≤ t j := by
  induction p with
  | nil _ sn => exact ⟨sn,sn⟩
  | cons _ a _ _ ih => exact ⟨a.1, ih.2⟩

/-- Either neither response is used or the first such response has small
initial shortfall. Its own shortfall also limits the opposite transfer. -/
theorem gate (p : Outside s t b c h) :
    (b = 0 ∧ c = 0) ∨ (s B ≤ 2*h ∧ c ≤ 2*h) ∨ (s C ≤ 2*h ∧ b ≤ 2*h) := by
  induction p with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons s u t b c h m a i rest ih =>
    have k := outsideCap (Outside.cons m a i rest)
    have g := (endpoints rest).2
    have n := m.nonneg
    by_cases hb : m.i = B
    · have z := a.2.2.1
      rw [hb] at z
      right; left
      constructor <;> linarith [k.nn,k.uB,g B]
    by_cases hc : m.i = C
    · have z := a.2.2.1
      rw [hc] at z
      right; right
      constructor <;> linarith [k.nn,k.uC,g C]
    have mb : m.mass U = 0 := by unfold Mix.mass; cases he : m.i <;> simp_all [wins]
    have mc : m.mass V = 0 := by unfold Mix.mass; cases he : m.i <;> simp_all [wins]
    have f := cap a
    rw [mb,mc] at f
    rw [mb,mc,zero_add,zero_add]
    rcases ih with e|⟨r,w⟩|⟨r,w⟩
    · exact .inl e
    · right; left
      constructor <;> linarith only [r,w,n,f.lB,m.mass_nn Y]
    · right; right
      constructor <;> linarith only [r,w,n,f.lC,m.mass_nn X]

theorem charge (k : Cap s t x b y c h) (e : ∀ j, s j ≤ t j)
    (d : x ≤ 2*h ∨ b ≤ 2*h ∨ y ≤ 2*h ∨ c ≤ 2*h) :
    x + b + y + c ≤ 20*h := by
  have r₁ : b ≤ x + 2*h := by linarith [k.uC, e C]
  have r₂ : y ≤ b + 2*h := by linarith [k.uE, e E]
  have r₃ : c ≤ y + 2*h := by linarith [k.uB, e B]
  have r₄ : x ≤ c + 2*h := by linarith [k.uD, e D]
  rcases d with d|d|d|d <;> linarith

/-- Exactly zero or one A segment. No bound on any other label. -/
def Restricted (s t : State) (g h : ℝ) : Prop :=
  (∃ b c, Outside s t b c h ∧ g = b + c) ∨
    ∃ u v b c p q k l m, Outside s u b c k ∧ Mix.Valid m u v ∧ m.i = A ∧
      Outside v t p q l ∧ g = b+c+m.score+p+q ∧ h = k+m.loss+l

theorem separation {g : ℝ} (path : Restricted s t g h) (e : ∀ j, s j ≤ t j) :
    g ≤ 20*h := by
  rcases path with ⟨b,c,p,rfl⟩|⟨u,v,b,c,p,q,k,l,m,pre,a,i,post,rfl,rfl⟩
  · have f := outsideCap p
    linarith [charge f e (.inl (by linarith [f.nn]))]
  have mb : m.mass U = 0 := by simp [Mix.mass,i,wins]
  have mc : m.mass V = 0 := by simp [Mix.mass,i,wins]
  have f := cap a
  rw [mb,mc] at f
  have r := outsideCap pre
  have w := outsideCap post
  have all : Cap s t (m.mass X) (b+p) (m.mass Y) (c+q) (k+m.loss+l) := by
    obtain ⟨_,_,_,_,_,_,_⟩ := r
    obtain ⟨_,_,_,_,_,_,_⟩ := f
    obtain ⟨_,_,_,_,_,_,_⟩ := w
    constructor <;> linarith
  have small : m.mass X ≤ 2*(k+m.loss+l) ∨ b+p ≤ 2*(k+m.loss+l) ∨
      m.mass Y ≤ 2*(k+m.loss+l) ∨ c+q ≤ 2*(k+m.loss+l) := by
    rcases gate post with ⟨hp,hq⟩|⟨j,_⟩|⟨j,_⟩
    · rcases gate pre with ⟨hb,_⟩|⟨_,hc⟩|⟨_,hb⟩
      · right; left; linarith [all.nn]
      · right; right; right; linarith [f.nn,w.nn]
      · right; left; linarith [f.nn,w.nn]
    · right; right; left; linarith [r.nn,f.lB,a.1 B]
    · left; linarith [r.nn,f.lC,a.1 C]
  rw [Mix.score, mb, mc]
  linarith [charge all e small]

inductive Path : State → State → ℝ → ℝ → Prop
  | nil (s : State) : Path s s 0 0
  | cons {s u t : State} {g h : ℝ} (m : Mix) (a : m.Valid s u) (rest : Path u t g h) :
      Path s t (m.score + g) (m.loss + h)

theorem Path.nn {g : ℝ} (p : Path s t g h) : 0 ≤ h := by
  induction p with
  | nil => exact le_rfl
  | cons m _ _ ih => exact add_nonneg m.nonneg ih

def pureStep (r : Row) (i : Col) : Mix :=
  ⟨i, fun a => if a = r then 1 else 0, by intro a; split <;> norm_num⟩

theorem pure_values (r : Row) (i : Col) :
    (pureStep r i).score = (if wins r i then 1 else 0) ∧
    (pureStep r i).loss = (if wins r i then 0 else 1) := by
  have a : (pureStep r i).score = (if wins r i then 1 else 0) := by
    cases r <;> cases i <;> norm_num [Mix.score, Mix.mass, pureStep, wins]
  have z := (pureStep r i).accounting
  rw [a] at z
  simp only [pureStep, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at z
  refine ⟨a, ?_⟩
  unfold pureStep; split <;> split_ifs at z <;> linarith

theorem pure_valid {r : Row} {i : Col} {s t : State}
    (h₀ : ∀ j, 0 ≤ s j) (h₁ : ∀ j, 0 ≤ t j) (a : s i = 0) (b : t i = 0)
    (d : ∀ j, t j = s j + (pay r i - pay r j)) :
    (pureStep r i).Valid s t := by
  refine ⟨h₀,h₁,a,b,fun j => ?_⟩
  simpa [pureStep, ite_mul] using d j

theorem circuit {g : ℝ} (p : Path (unit D) t g h) : Path (unit D) t (4+g) h := by
  have a : (pureStep X A).Valid (unit D) (unit C) := by
    apply pure_valid <;> first | (intro j; cases j <;> norm_num [pay,unit]) | norm_num [unit]
  have b : (pureStep U B).Valid (unit C) (unit E) := by
    apply pure_valid <;> first | (intro j; cases j <;> norm_num [pay,unit]) | norm_num [unit]
  have c : (pureStep Y A).Valid (unit E) (unit B) := by
    apply pure_valid <;> first | (intro j; cases j <;> norm_num [pay,unit]) | norm_num [unit]
  have d : (pureStep V C).Valid (unit B) (unit D) := by
    apply pure_valid <;> first | (intro j; cases j <;> norm_num [pay,unit]) | norm_num [unit]
  have z := Path.cons _ a (.cons _ b (.cons _ c (.cons _ d p)))
  simp only [(pure_values X A).1,(pure_values X A).2,(pure_values U B).1,(pure_values U B).2,
    (pure_values Y A).1,(pure_values Y A).2,(pure_values V C).1,(pure_values V C).2,
    wins,ite_true,zero_add,← add_assoc] at z
  norm_num at z
  exact z

theorem seed (n : ℕ) : Path 0 (unit D) (4*n) 1 := by
  have loops : Path (unit D) (unit D) (4*n) 0 := by
    induction n with
    | zero => simpa using Path.nil (unit D)
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_comm]
      exact circuit ih
  have a : (pureStep (neg D) A).Valid 0 (unit D) := by
    apply pure_valid <;> first | (intro j; cases j <;> norm_num [pay,unit]) | norm_num [unit]
  have z := Path.cons _ a loops
  rw [(pure_values (neg D) A).1,(pure_values (neg D) A).2] at z
  simpa [wins] using z

def values : Set ℝ := {z | ∃ t g h, Path 0 t g h ∧ 0 < g+h ∧ z = g/(g+h)}

theorem value_one : IsLUB values 1 := by
  constructor
  · rintro _ ⟨t,g,h,p,d,rfl⟩
    exact (div_le_iff₀ d).mpr (by linarith [p.nn])
  · intro z hz
    by_contra! bad
    obtain ⟨n,hn⟩ := exists_nat_gt (z / (1-z))
    have f := (div_lt_iff₀ (by linarith : 0 < 1-z)).mp hn
    have a : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have d : (0:ℝ) < 4*n+1 := by linarith
    have q : 4*(n:ℝ)/(4*n+1) ≤ z := hz ⟨_,_,_,seed n,d,rfl⟩
    nlinarith [(div_le_iff₀ d).mp q]

theorem short_bound {g : ℝ} (p : Restricted s t g h) (d : 0 < g+h)
    (mode : s = 0 ∨ ∃ k : ℝ, 1 ≤ k ∧ ∀ j, t j = k * s j) :
    g/(g+h) ≤ 20/21 := by
  have e : (∀ j, 0 ≤ s j) ∧ ∀ j, 0 ≤ t j := by
    rcases p with ⟨_,_,a,_⟩|⟨_,_,_,_,_,_,_,_,_,a,_,_,b',_⟩
    · exact endpoints a
    · exact ⟨(endpoints a).1,(endpoints b').2⟩
  have k : ∀ j, s j ≤ t j := by
    intro j
    rcases mode with h0|⟨k,hk,hj⟩
    · rw [h0]; exact e.2 j
    · rw [hj]; exact le_mul_of_one_le_left (e.1 j) hk
  apply (div_le_iff₀ d).mpr
  linarith [separation p k]

/-- Neither type of proposed witness can realize the supremum. -/
theorem refutation : IsLUB values 1 ∧
    ¬ ∃ s t g h, Restricted s t g h ∧ 0 < g+h ∧
      (s = 0 ∨ ∃ k : ℝ, 1 ≤ k ∧ ∀ j, t j = k * s j) ∧
      IsLUB values (g/(g+h)) := by
  refine ⟨value_one, ?_⟩
  rintro ⟨s,t,g,h,p,d,mode,w⟩
  have eq := w.unique value_one
  linarith [short_bound p d mode]

#print axioms refutation
#print axioms strict
#print axioms spans
#print axioms Mix.accounting
#print axioms Mix.noise
#print axioms gate
#print axioms separation
#print axioms circuit
#print axioms seed
#print axioms value_one
#print axioms short_bound
end Revisit
