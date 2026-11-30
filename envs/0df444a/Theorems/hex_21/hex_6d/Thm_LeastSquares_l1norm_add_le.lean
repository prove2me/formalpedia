-- Prove2me | Theorems.hex_21.hex_6d.Thm_LeastSquares_l1norm_add_le
-- name    : LeastSquares.l1norm_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:05.882129+00:00
-- url     : https://prove2.me/theorems/216dae63-43b6-5e41-96e4-4a91c84db752
-- title:
--   Least Squares: l1norm add le
-- statement:
--   ℓ₁ norm satisfies triangle inequality
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L108-L117
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L108-L117

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1norm_add_le (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    l1norm (θ₁ + θ₂) ≤ l1norm θ₁ + l1norm θ₂ := by sorry
