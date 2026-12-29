# Why optimal play against a mean-based learner can require a return to the same region

[Zenodo DOI](https://doi.org/10.5281/zenodo.25745211)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Deng, Schneider and Sivan, NeurIPS 2019, §4.2, p. 8, Conjecture 10](https://proceedings.neurips.cc/paper_files/paper/2019/file/8b6dd7db9af49e67306feb59a8bdc52c-Paper.pdf#page=8). Negative answer. In a 14 × 5 game the control supremum is 1, but paths from zero or from P to λP (λ ≥ 1) using response A at most once earn at most 20/21 on average. Both distinct-region templates fail, even allowing ties and arbitrary row mixtures. This does not disprove a step bound without distinctness or settle general computability. No priority claim.

[Deng、Schneider、Sivan，NeurIPS 2019，§4.2，第 8 页猜想 10](https://proceedings.neurips.cc/paper_files/paper/2019/file/8b6dd7db9af49e67306feb59a8bdc52c-Paper.pdf#page=8)。否定解。一个 14 × 5 博弈的控制值上确界为 1，但从零出发或从 P 返回 λP（λ≥1）且响应 A 至多用一次的路径平均至多 20/21。允许平手选区和任意行混合，仍排除两种响应区互异的证书。不否定去掉互异条件的纯步数界，不解一般可计算性，不主张首次。

## Verification

Lean 4.36.0 with pinned Mathlib, sh verify.sh, eleven standard-axiom checks. Real row masses, payoff witnesses, shortfall dynamics, gate and budget estimates, value one and exclusion of both endpoint types. Coordinate equivalence, scaling, the implication from distinct labels, strict interiors, limiting profile and perturbation stability are on paper.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Yuan Deng, Jon Schneider and Balasubramanian Sivan · NeurIPS 32 (2019), 1577–1585 · Conjecture 10, p. 8](https://proceedings.neurips.cc/paper_files/paper/2019/file/8b6dd7db9af49e67306feb59a8bdc52c-Paper.pdf#page=8)
- [Author version · Conjecture 11, p. 9](https://arxiv.org/pdf/1909.13861v2#page=9)
- [Arunachaleswaran, Collina and Schneider · EC 2024 · full version, Lemmas 5.7–5.9](https://arxiv.org/pdf/2402.09549#page=21)
- [Assos, Dagan and Daskalakis · NeurIPS 2024, pp. 8–9](https://proceedings.neurips.cc/paper_files/paper/2024/file/4476dd7320e0eba63961990d73525064-Paper-Conference.pdf#page=8)
- [Su and Vlatakis-Gkaragkounis · finite-horizon hardness](https://arxiv.org/abs/2610.36261)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
