-- Prove2me | Theorems.hex_0a.hex_0b.Thm_LeastSquares_mem_linearLocalizedBall_iff
-- name    : LeastSquares.mem_linearLocalizedBall_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:49:58.046736+00:00
-- url     : https://prove2.me/theorems/0a0bf0bf-4a86-5694-9a3e-e82943bdd4e3
-- title:
--   Least Squares: mem linear Localized Ball iff
-- statement:
--   A linear predictor ⟨θ, ·⟩ is in the localized ball iff ‖Xθ‖ ≤ δ√n
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LocalizedBall.lean#L57-L91
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LocalizedBall.lean#L57-L91

import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.mem_linearLocalizedBall_iff (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (fun z => @inner ℝ _ _ θ z) ∈ linearLocalizedBall n d δ x ↔
    ‖designMatrixMul x θ‖ ≤ δ * Real.sqrt n := by sorry
