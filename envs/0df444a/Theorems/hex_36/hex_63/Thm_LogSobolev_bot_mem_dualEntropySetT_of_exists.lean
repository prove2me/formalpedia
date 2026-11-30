-- Prove2me | Theorems.hex_36.hex_63.Thm_LogSobolev_bot_mem_dualEntropySetT_of_exists
-- name    : LogSobolev.bot_mem_dualEntropySetT_of_exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:08.036344+00:00
-- url     : https://prove2.me/theorems/366352b1-2e1b-51df-babf-b83f4010ba82
-- title:
--   Log Sobolev: bot mem dual Entropy Set T of exists
-- statement:
--   The set dualEntropySetT contains ⊥ (when there exists T = 0 on {Y > 0}).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L138-L145
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L138-L145

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.bot_mem_dualEntropySetT_of_exists [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (h_exists : ∃ T : Ω → ℝ, Measurable T ∧ (0 ≤ᵐ[μ] T) ∧ Integrable T μ ∧
                (0 < ∫ ω, T ω ∂μ) ∧ ¬∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω) :
    ⊥ ∈ dualEntropySetT μ Y := by sorry
