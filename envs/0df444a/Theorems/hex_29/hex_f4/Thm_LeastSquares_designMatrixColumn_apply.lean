-- Prove2me | Theorems.hex_29.hex_f4.Thm_LeastSquares_designMatrixColumn_apply
-- name    : LeastSquares.designMatrixColumn_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:12.719344+00:00
-- url     : https://prove2.me/theorems/29f44c95-5788-5f19-9e81-849039f1a51e
-- title:
--   Least Squares: design Matrix Column apply
-- statement:
--   Column access lemma
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L59-L60
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L59-L60

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.designMatrixColumn_apply (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) (i : Fin n) :
    (designMatrixColumn x j) i = (x i) j := by sorry
