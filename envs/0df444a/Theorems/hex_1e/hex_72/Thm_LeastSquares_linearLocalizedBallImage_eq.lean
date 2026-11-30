-- Prove2me | Theorems.hex_1e.hex_72.Thm_LeastSquares_linearLocalizedBallImage_eq
-- name    : LeastSquares.linearLocalizedBallImage_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:36.071207+00:00
-- url     : https://prove2.me/theorems/1e728fa2-0437-5a43-8d56-1c3981dfeced
-- title:
--   Least Squares: linear Localized Ball Image eq
-- statement:
--   Characterization of the empirical image of the localized ball
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LocalizedBall.lean#L121-L149
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LocalizedBall.lean#L121-L149

import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearLocalizedBallImage_eq (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    linearLocalizedBallImage n d δ x =
    {v : EmpiricalSpace n | ∃ θ : EuclideanSpace ℝ (Fin d),
      ‖designMatrixMul x θ‖ ≤ δ * Real.sqrt n ∧
      v = fun i => @inner ℝ _ _ θ (x i)} := by sorry
