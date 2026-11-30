-- Prove2me | Theorems.hex_40.hex_b9.Thm_LeastSquares_isLeastSquaresEstimator_le_of_mem
-- name    : LeastSquares.isLeastSquaresEstimator.le_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:29:05.907155+00:00
-- url     : https://prove2.me/theorems/40b92746-414f-5952-b867-9ca359cd040d
-- title:
--   is Least Squares Estimator: le of mem
-- statement:
--   The optimality condition of least squares
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L238-L241
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L238-L241

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.isLeastSquaresEstimator.le_of_mem {n : ℕ} {y : Fin n → ℝ} {F : Set (X → ℝ)} {x : Fin n → X}
    {f_hat : X → ℝ} (h : isLeastSquaresEstimator y F x f_hat) {f : X → ℝ} (hf : f ∈ F) :
    ∑ i, (y i - f_hat (x i))^2 ≤ ∑ i, (y i - f (x i))^2 := by sorry
