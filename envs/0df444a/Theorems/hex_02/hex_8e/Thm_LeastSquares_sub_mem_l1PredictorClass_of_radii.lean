-- Prove2me | Theorems.hex_02.hex_8e.Thm_LeastSquares_sub_mem_l1PredictorClass_of_radii
-- name    : LeastSquares.sub_mem_l1PredictorClass_of_radii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:30.478837+00:00
-- url     : https://prove2.me/theorems/028eef67-dd37-5aef-902b-a986a6ad1ef9
-- title:
--   Least Squares: sub mem l1 Predictor Class of radii
-- statement:
--   Subtraction: if f ∈ F(R₁) and g ∈ F(R₂), then f - g ∈ F(R₁ + R₂)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L152-L157
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L152-L157

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.sub_mem_l1PredictorClass_of_radii {f g : (EuclideanSpace ℝ (Fin d)) → ℝ} {R₁ R₂ : ℝ}
    (hf : f ∈ l1PredictorClass d R₁) (hg : g ∈ l1PredictorClass d R₂) :
    f - g ∈ l1PredictorClass d (R₁ + R₂) := by sorry
