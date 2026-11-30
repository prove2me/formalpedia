-- Prove2me | Theorems.hex_0c.hex_e2.Thm_LeastSquares_l1LocalizedBall_param_bound
-- name    : LeastSquares.l1LocalizedBall_param_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:31.248402+00:00
-- url     : https://prove2.me/theorems/0ce2e01b-d1a0-57b7-8ac1-976d816b64bb
-- title:
--   Least Squares: l1 Localized Ball param bound
-- statement:
--   Functions in B_n(δ) correspond to parameter differences Δ with ‖Δ‖₁ ≤ 2R
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L74-L82
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L74-L82

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1LocalizedBall_param_bound {d : ℕ} {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {h : (EuclideanSpace ℝ (Fin d)) → ℝ} (hh : h ∈ l1LocalizedBall d R δ θ_star x) :
    ∃ Δ : EuclideanSpace ℝ (Fin d), l1norm Δ ≤ 2 * R ∧
      (h = fun y => @inner ℝ _ _ Δ y) ∧
      empiricalNorm n (fun i => @inner ℝ _ _ Δ (x i)) ≤ δ := by sorry
