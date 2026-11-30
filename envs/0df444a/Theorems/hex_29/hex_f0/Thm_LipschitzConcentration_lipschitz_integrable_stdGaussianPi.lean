-- Prove2me | Theorems.hex_29.hex_f0.Thm_LipschitzConcentration_lipschitz_integrable_stdGaussianPi
-- name    : LipschitzConcentration.lipschitz_integrable_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:15.686137+00:00
-- url     : https://prove2.me/theorems/29f04b04-4397-5cff-bd48-4611e9c723cb
-- title:
--   Lipschitz Concentration: lipschitz integrable std Gaussian Pi
-- statement:
--   Lipschitz functions are integrable under stdGaussianPi
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L89-L101
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L89-L101

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}

theorem LipschitzConcentration.lipschitz_integrable_stdGaussianPi (f : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : LipschitzWith (Real.toNNReal L) f) :
    Integrable f (GaussianMeasure.stdGaussianPi n) := by sorry
