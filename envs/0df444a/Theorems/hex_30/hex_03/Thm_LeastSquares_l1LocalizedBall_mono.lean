-- Prove2me | Theorems.hex_30.hex_03.Thm_LeastSquares_l1LocalizedBall_mono
-- name    : LeastSquares.l1LocalizedBall_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:49.785828+00:00
-- url     : https://prove2.me/theorems/30036e3a-3d7c-569c-98bb-d77d49917b75
-- title:
--   Least Squares: l1 Localized Ball mono
-- statement:
--   Monotonicity: B_n(δ₁) ⊆ B_n(δ₂) when δ₁ ≤ δ₂
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L113-L117
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L113-L117

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1LocalizedBall_mono {d : ℕ} {R δ₁ δ₂ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hδ : δ₁ ≤ δ₂) :
    l1LocalizedBall d R δ₁ θ_star x ⊆ l1LocalizedBall d R δ₂ θ_star x := by sorry
