-- Prove2me | Theorems.hex_13.hex_10.Thm_LogSobolev_entropySquare_eq
-- name    : LogSobolev.entropySquare_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:46.285756+00:00
-- url     : https://prove2.me/theorems/1310578e-76e7-593a-ae41-3978ef48459c
-- title:
--   Log Sobolev: entropy Square eq
-- statement:
--   The entropy of f² is always well-defined in the sense that the integrand
--       f² * log(f²) = 2 * f² * log|f| is measurable when f is.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean#L135-L136
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean#L135-L136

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

theorem LogSobolev.entropySquare_eq (μ : Measure Ω) (f : Ω → ℝ) :
    entropySquare μ f = entropy μ (f · ^2) := by sorry
