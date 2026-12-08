-- Prove2me | Theorems.hex_28.hex_a7.Thm_QDriftCompiler_eq_E18
-- name    : QDriftCompiler.eq_E18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:29.308772+00:00
-- url     : https://prove2.me/theorems/28a71da4-e613-56a4-b803-d765bc688a8a
-- title:
--   Eq. (E18) — the same split minimises the random-Trotter phase-estimation cost
-- statement:
--   For every $m\ge1$, $\varepsilon_{tot}>0$, $L\ge1$ and $\Lambda_A>0$, the point $\varepsilon_j=\varepsilon_{tot}\frac{2^j}{2(2^m-1)}$ is positive with $\sum_j\varepsilon_j=\varepsilon_{tot}$ and minimises $\sum_{j=1}^m8L^2\big(\frac{2\pi^3\Lambda_A^38^j}{\varepsilon_j}\big)^{1/2}$ over all positive $\varepsilon$ with $\sum_j\varepsilon_j=\varepsilon_{tot}$.
--
--   Differences from the source:
--   - reading: 'The optimal choice of ε_j obeying the relevant constraints' → the point is feasible and its cost is ≤ the cost of every feasible ε; reason: this is what 'optimal' means; uniqueness is not claimed
--   - reading: '∼ ε_tot 2^{j−1−m}' → not stated; reason: an approximation for 2^m ≫ 1, not part of the claim
--   - encoding: rounds j = 1, …, m → j : Fin m with exponent j.val + 1; reason: relabelling; same instances
-- source:
--   arXiv:1811.08017v2, Eq. (E18) (p. 10)

import Mathlib
import Definitions.hex_c1.hex_df.Def_QDriftCompiler_PhaseCosts

noncomputable section

namespace QDriftCompiler

/-- arXiv:1811.08017v2, Eq. (E18) (p. 10): for `m ≥ 1`, `ε_tot > 0`, `L ≥ 1` and `Λ_A > 0`, the split
`ε_j = ε_tot 2^j/(2(2^m − 1))` is feasible and minimises
`Σ_{j=1}^m 8L²(2π³Λ_A³8^j/ε_j)^{1/2}` over all positive `ε` with `Σ_j ε_j = ε_tot`. -/
theorem eq_E18 (m : ℕ) (hm : 1 ≤ m) (εtot : ℝ) (hε : 0 < εtot) (L : ℕ) (hL : 1 ≤ L)
    (ΛA : ℝ) (hΛ : 0 < ΛA) :
    (∀ j, 0 < optimalSplit m εtot j) ∧ ∑ j, optimalSplit m εtot j = εtot ∧
    (∀ ε : Fin m → ℝ, (∀ j, 0 < ε j) → ∑ j, ε j = εtot →
      trotterPhaseCost m L ΛA (optimalSplit m εtot) ≤ trotterPhaseCost m L ΛA ε) := by sorry

end QDriftCompiler
