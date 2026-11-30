-- Prove2me | Theorems.hex_39.hex_75.Thm_LeastSquares_empColumn_apply
-- name    : LeastSquares.empColumn_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:21.961149+00:00
-- url     : https://prove2.me/theorems/3975489a-5e1f-549d-9752-b51b196b508d
-- title:
--   Least Squares: emp Column apply
-- statement:
--   The empColumn applied at index i equals the j-th coordinate of x_i
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L60-L61
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L60-L61

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.empColumn_apply (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) (i : Fin n) :
    empColumn x j i = (x i) j := by sorry
