-- Prove2me | Theorems.hex_07.hex_a1.Thm_LogSobolev_entropy_nonneg
-- name    : LogSobolev.entropy_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:59:54.053154+00:00
-- url     : https://prove2.me/theorems/07a12551-3437-53f0-9fe1-1a68974e2bea
-- title:
--   Log Sobolev: entropy nonneg
-- statement:
--   Entropy is nonnegative for probability measures and nonnegative integrands.
--       This is the fundamental property of entropy.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean#L114-L120
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean#L114-L120

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.entropy_nonneg [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_nn : 0 ≤ᵐ[μ] f)
    (hf_int : Integrable f μ)
    (hf_log_int : Integrable (fun ω => f ω * log (f ω)) μ) :
    0 ≤ entropy μ f := by sorry
