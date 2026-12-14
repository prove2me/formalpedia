-- Prove2me | Theorems.hex_2f.hex_98.Thm_QDriftCompiler_eq_E6_E8
-- name    : QDriftCompiler.eq_E6_E8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:29.808151+00:00
-- url     : https://prove2.me/theorems/2f9877b6-7822-5d38-b0d5-a2fb9b98d2b4
-- title:
--   Eqs. (E6)–(E8) — optimal error split for qDRIFT phase estimation
-- statement:
--   For every $m\ge1$ and $\varepsilon_{tot}>0$, the point $\varepsilon_j=\varepsilon_{tot}\frac{2^j}{2(2^m-1)}$ ($j=1,\dots,m$) is positive with $\sum_j\varepsilon_j=\varepsilon_{tot}$ and minimises $\sum_{j=1}^m\frac{4^j\pi^2}{\varepsilon_j}$ over all positive $\varepsilon$ with $\sum_j\varepsilon_j=\varepsilon_{tot}$ (E6). At this point $N(j)=\frac{4^j\pi^2}{\varepsilon_j}=2\frac{2^j\pi^2(2^m-1)}{\varepsilon_{tot}}$ (E7) and $\sum_{j=1}^mN(j)=4\frac{\pi^2(2^m-1)^2}{\varepsilon_{tot}}$ (E8).
--
--   Differences from the source:
--   - reading: 'select ε_j that minimizes Σ_j N(j) … this is achieved by setting (E6)' → the point is feasible and its cost is ≤ the cost of every feasible ε; reason: this is what 'achieves the minimum' means; uniqueness is not claimed
--   - encoding: rounds j = 1, …, m → j : Fin m with exponent j.val + 1; reason: relabelling; same instances
-- source:
--   arXiv:1811.08017v2, Eqs. (E6)-(E8) (p. 9)

import Mathlib
import Definitions.hex_c1.hex_df.Def_QDriftCompiler_PhaseCosts

noncomputable section

namespace QDriftCompiler

/-- arXiv:1811.08017v2, Eqs. (E6)-(E8) (p. 9): for `m ≥ 1` and `ε_tot > 0`, the split
`ε_j = ε_tot 2^j/(2(2^m − 1))` is feasible (positive, summing to `ε_tot`) and minimises
`Σ_{j=1}^m 4^jπ²/ε_j` over all positive `ε` with `Σ_j ε_j = ε_tot` (E6); there
`N(j) = 4^jπ²/ε_j = 2·2^jπ²(2^m − 1)/ε_tot` (E7) and `Σ_{j=1}^m N(j) = 4π²(2^m − 1)²/ε_tot` (E8).
Round `j` of the paper is `j.val + 1`. -/
theorem eq_E6_E8 (m : ℕ) (hm : 1 ≤ m) (εtot : ℝ) (hε : 0 < εtot) :
    (∀ j, 0 < optimalSplit m εtot j) ∧ ∑ j, optimalSplit m εtot j = εtot ∧
    (∀ ε : Fin m → ℝ, (∀ j, 0 < ε j) → ∑ j, ε j = εtot →
      qdriftPhaseCost m (optimalSplit m εtot) ≤ qdriftPhaseCost m ε) ∧
    (∀ j : Fin m, (4 : ℝ) ^ (j.val + 1) * Real.pi ^ 2 / optimalSplit m εtot j =
      2 * (2 : ℝ) ^ (j.val + 1) * Real.pi ^ 2 * ((2 : ℝ) ^ m - 1) / εtot) ∧
    qdriftPhaseCost m (optimalSplit m εtot) = 4 * Real.pi ^ 2 * ((2 : ℝ) ^ m - 1) ^ 2 / εtot := by sorry

end QDriftCompiler
