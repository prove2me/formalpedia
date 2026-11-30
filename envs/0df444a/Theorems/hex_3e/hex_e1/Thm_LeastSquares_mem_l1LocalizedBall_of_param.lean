-- Prove2me | Theorems.hex_3e.hex_e1.Thm_LeastSquares_mem_l1LocalizedBall_of_param
-- name    : LeastSquares.mem_l1LocalizedBall_of_param
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:49.843152+00:00
-- url     : https://prove2.me/theorems/3ee1ec87-2a5d-5442-8d61-86870214319e
-- title:
--   Least Squares: mem l1 Localized Ball of param
-- statement:
--   If ‖Δ‖₁ ≤ 2R and empirical norm ≤ δ, then the function is in B_n(δ)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L101-L110
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L101-L110

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.mem_l1LocalizedBall_of_param {d : ℕ} {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : l1norm θ ≤ R)
    (h_emp : empiricalNorm n (fun i => @inner ℝ _ _ (θ - θ_star) (x i)) ≤ δ) :
    (fun y => @inner ℝ _ _ (θ - θ_star) y) ∈ l1LocalizedBall d R δ θ_star x := by sorry
