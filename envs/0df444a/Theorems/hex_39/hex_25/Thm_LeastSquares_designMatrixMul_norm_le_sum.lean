-- Prove2me | Theorems.hex_39.hex_25.Thm_LeastSquares_designMatrixMul_norm_le_sum
-- name    : LeastSquares.designMatrixMul_norm_le_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:19.868672+00:00
-- url     : https://prove2.me/theorems/3925de10-0060-500b-86b3-641605e829b7
-- title:
--   Least Squares: design Matrix Mul norm le sum
-- statement:
--   Key triangle inequality for design matrix multiplication:
--   ‖Xθ‖₂ ≤ Σⱼ |θⱼ| · ‖Xⱼ‖₂
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L86-L95
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L86-L95

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.designMatrixMul_norm_le_sum (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖designMatrixMul x θ‖ ≤ ∑ j : Fin d, ‖θ j‖ * ‖designMatrixColumn x j‖ := by sorry
