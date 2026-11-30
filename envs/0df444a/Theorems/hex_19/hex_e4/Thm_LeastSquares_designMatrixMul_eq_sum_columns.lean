-- Prove2me | Theorems.hex_19.hex_e4.Thm_LeastSquares_designMatrixMul_eq_sum_columns
-- name    : LeastSquares.designMatrixMul_eq_sum_columns
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:26.179161+00:00
-- url     : https://prove2.me/theorems/19e4909a-bbce-559a-be6f-434aec73dbbd
-- title:
--   Least Squares: design Matrix Mul eq sum columns
-- statement:
--   The design matrix multiplication can be written as Σⱼ θⱼ · Xⱼ
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L74-L82
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L74-L82

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.designMatrixMul_eq_sum_columns (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    designMatrixMul x θ = ∑ j : Fin d, (θ j) • designMatrixColumn x j := by sorry
