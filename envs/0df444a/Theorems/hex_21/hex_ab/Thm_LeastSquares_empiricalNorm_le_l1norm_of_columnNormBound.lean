-- Prove2me | Theorems.hex_21.hex_ab.Thm_LeastSquares_empiricalNorm_le_l1norm_of_columnNormBound
-- name    : LeastSquares.empiricalNorm_le_l1norm_of_columnNormBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:04.804311+00:00
-- url     : https://prove2.me/theorems/21ab49ca-9cb2-5546-8c0f-8f62387b9e1e
-- title:
--   Least Squares: empirical Norm le l1norm of column Norm Bound
-- statement:
--   Main theorem: Under column norm bound, ‖f_θ‖_n ≤ ‖θ‖₁
--   This is the key insight for high-dimensional ℓ₁ regression.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L99-L125
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L99-L125

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.empiricalNorm_le_l1norm_of_columnNormBound (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (hcol : columnNormBound x) (hn : 0 < n) :
    empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) ≤ l1norm θ := by sorry
