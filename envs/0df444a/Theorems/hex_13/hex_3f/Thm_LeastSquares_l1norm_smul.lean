-- Prove2me | Theorems.hex_13.hex_3f.Thm_LeastSquares_l1norm_smul
-- name    : LeastSquares.l1norm_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:05.877151+00:00
-- url     : https://prove2.me/theorems/133f190b-8fda-5eef-8446-ef6d9a037a3d
-- title:
--   Least Squares: l1norm smul
-- statement:
--   ℓ₁ norm scales by |c|
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L61-L65
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L61-L65

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1norm_smul (c : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    l1norm (c • θ) = |c| * l1norm θ := by sorry
