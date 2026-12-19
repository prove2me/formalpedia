-- Prove2me | Theorems.hex_44.hex_00.Thm_AutobidInapprox_welfare_gap_param_choice
-- name    : AutobidInapprox.welfare_gap_param_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:05:36.98609+00:00
-- url     : https://prove2.me/theorems/4400463a-0139-5a88-8b7f-b22f5b8e4020
-- title:
--   Parameter choice concluding Theorem 3.14: gap $2-\varepsilon'$
-- statement:
--   This is the concluding parameter choice of Theorem 3.14 (welfare inapproximability $2-\varepsilon'$).
--
--   Per edge of the label cover instance, the completeness case yields an equilibrium of welfare at least
--   $$(1+\varepsilon)+(1-2\varepsilon)=2-\varepsilon,$$
--   consisting of the edge item plus a $(1-2\varepsilon)$ fraction of the incumbent edge item. In the soundness case every equilibrium has welfare at most $1+\varepsilon+3\delta$ per edge (bound (9) with the parameter choice of Section A.2; see `label_cover_welfare_soundness_arith` with $\gamma=0$).
--
--   For every $\varepsilon'\in(0,1]$ there exist $\varepsilon\in(0,1)$ and $\delta>0$ such that
--   $$(2-\varepsilon')\,(1+\varepsilon+3\delta)\ \le\ 2-\varepsilon .$$
--
--   Consequently the ratio between the two cases is at least $2-\varepsilon'$, which is the factor in Theorem 3.14.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, bound (9) and completeness LWel >= (1+eps)|E| + (1-2eps) sum OR (p. 16) leading to Theorem 3.14, with parameters of Section A.2

import Mathlib

namespace AutobidInapprox

/-- **Final parameter choice for Theorem 3.14** (arXiv:2602.09110v1, pp. 16 and A.2). Per edge,
completeness gives welfare `(1+ε) + (1−2ε) = 2 − ε` and soundness at most `1 + ε + 3δ`
(`label_cover_welfare_soundness_arith` with `γ = 0`). For every `ε' ∈ (0, 1]` there are
`ε, δ > 0` with `2 − ε ≥ (2 − ε')(1 + ε + 3δ)`, i.e. a gap of `2 − ε'`. -/
theorem welfare_gap_param_choice (ε' : ℝ) (h0 : 0 < ε') (h1 : ε' ≤ 1) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ (1 + ε) + (1 - 2 * ε) = 2 - ε ∧
      (2 - ε') * (1 + ε + 3 * δ) ≤ 2 - ε := by sorry

end AutobidInapprox
