-- Prove2me | Theorems.hex_01.hex_a9.Thm_LeastSquares_l1ShiftedClass_superset
-- name    : LeastSquares.l1ShiftedClass_superset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:03.431742+00:00
-- url     : https://prove2.me/theorems/01a970ec-2c58-505f-85c4-6a28af1ff76e
-- title:
--   Least Squares: l1 Shifted Class superset
-- statement:
--   The full ℓ₁ shifted class with radius 2R contains all linear predictors with ‖Δ‖₁ ≤ 2R
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L156-L162
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L156-L162

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1ShiftedClass_superset {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) :
    l1ShiftedClass d R θ_star ⊆
    {h | ∃ Δ : EuclideanSpace ℝ (Fin d), l1norm Δ ≤ 2 * R ∧
         h = fun x => @inner ℝ _ _ Δ x} := by sorry
