-- Prove2me | Theorems.hex_30.hex_cd.Thm_QDriftCompiler_lambda_le_L_mul_Lambda
-- name    : QDriftCompiler.lambda_le_L_mul_Lambda
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:47.858472+00:00
-- url     : https://prove2.me/theorems/30cddfd5-bd25-5d22-8a06-c07123a20c66
-- title:
--   $\lambda\le\Lambda L$ (p. 3)
-- statement:
--   For $L\ge1$ and weights $h_1,\dots,h_L>0$, with $\lambda=\sum_jh_j$ and $\Lambda=\max_jh_j$: $\lambda\le\Lambda L$.
--
--   Differences from the source:
--   - encoding: L ≥ 1 → [NeZero L]; reason: the instance says L ≠ 0, i.e. L ≥ 1; it makes max_j h_j defined
--   - encoding: terms j = 1, …, L → j : Fin L (0-based); reason: relabelling of the index set; same instances
-- source:
--   arXiv:1811.08017v2, λ ≤ ΛL (p. 3) (p. 3)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, p. 3: `λ ≤ ΛL`, i.e. `Σ_{j=1}^L h_j ≤ L · max_j h_j` for `L ≥ 1`
positive weights. -/
theorem lambda_le_L_mul_Lambda {L : ℕ} [NeZero L] (h : Fin L → ℝ) (hh : ∀ j, 0 < h j) :
    lam h ≤ (L : ℝ) * maxWeight h := by sorry

end QDriftCompiler
