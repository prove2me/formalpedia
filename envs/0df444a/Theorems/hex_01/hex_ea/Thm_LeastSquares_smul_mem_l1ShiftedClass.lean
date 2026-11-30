-- Prove2me | Theorems.hex_01.hex_ea.Thm_LeastSquares_smul_mem_l1ShiftedClass
-- name    : LeastSquares.smul_mem_l1ShiftedClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:57.633532+00:00
-- url     : https://prove2.me/theorems/01ea2301-441b-571c-9455-035ae8ff2609
-- title:
--   Least Squares: smul mem l1 Shifted Class
-- statement:
--   Scalar multiplication preserves membership in shifted class for α ∈ [0,1]
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L65-L90
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L65-L90

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.smul_mem_l1ShiftedClass {h : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d)} {α : ℝ}
    (hθ_star : l1norm θ_star ≤ R) (hh : h ∈ l1ShiftedClass d R θ_star)
    (hα_pos : 0 ≤ α) (hα_le : α ≤ 1) :
    α • h ∈ l1ShiftedClass d R θ_star := by sorry
