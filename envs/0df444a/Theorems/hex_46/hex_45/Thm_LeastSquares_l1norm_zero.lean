-- Prove2me | Theorems.hex_46.hex_45.Thm_LeastSquares_l1norm_zero
-- name    : LeastSquares.l1norm_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:08.515412+00:00
-- url     : https://prove2.me/theorems/464558a5-3469-5e9e-ac27-1ad0b398ab67
-- title:
--   Least Squares: l1norm zero
-- statement:
--   ℓ₁ norm of zero is zero
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L57-L58
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L57-L58

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1norm_zero : l1norm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by sorry
