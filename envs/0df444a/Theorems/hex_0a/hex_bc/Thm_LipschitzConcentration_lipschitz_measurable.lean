-- Prove2me | Theorems.hex_0a.hex_bc.Thm_LipschitzConcentration_lipschitz_measurable
-- name    : LipschitzConcentration.lipschitz_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:52:39.766437+00:00
-- url     : https://prove2.me/theorems/0abc0c68-6fe4-557a-b434-c1ce4a8f9026
-- title:
--   Lipschitz Concentration: lipschitz measurable
-- statement:
--   Lipschitz functions are measurable (via continuity)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L19-L22
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L19-L22

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}

theorem LipschitzConcentration.lipschitz_measurable (f : (Fin n → ℝ) → ℝ) (L : ℝ)
    (hf : LipschitzWith (Real.toNNReal L) f) :
    Measurable f := by sorry
