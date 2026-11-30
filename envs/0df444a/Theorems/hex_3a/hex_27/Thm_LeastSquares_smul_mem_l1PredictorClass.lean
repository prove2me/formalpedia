-- Prove2me | Theorems.hex_3a.hex_27.Thm_LeastSquares_smul_mem_l1PredictorClass
-- name    : LeastSquares.smul_mem_l1PredictorClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:29.881132+00:00
-- url     : https://prove2.me/theorems/3a27fb4a-87c0-5349-9b3a-e78e5c69b482
-- title:
--   Least Squares: smul mem l1 Predictor Class
-- statement:
--   Scalar multiplication preserves membership for α ∈ [0,1]
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L78-L91
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L78-L91

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.smul_mem_l1PredictorClass {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ} {α : ℝ}
    (hf : f ∈ l1PredictorClass d R) (hα_pos : 0 ≤ α) (hα_le : α ≤ 1) :
    α • f ∈ l1PredictorClass d R := by sorry
