-- Prove2me | solution 1 for mean_le_log_mgf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:05:17.85169+00:00
-- url     : https://prove2.me/submissions/c388baf0-ebeb-4515-a0c7-7a65fb06c853

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure

set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX_int : Integrable X μ)
    {t : ℝ} (ht : 0 < t) (hexpX_int : Integrable (fun ω => exp (t * X ω)) μ) :
    ∫ ω, X ω ∂μ ≤ (1/t) * log (∫ ω, exp (t * X ω) ∂μ) := by
  have hconv : ConvexOn ℝ Set.univ exp := convexOn_exp
  have hcont : ContinuousOn exp Set.univ := continuous_exp.continuousOn
  have hclosed : IsClosed (Set.univ : Set ℝ) := isClosed_univ
  have htX_int : Integrable (fun ω => t * X ω) μ := hX_int.const_mul t
  have h := hconv.map_integral_le hcont hclosed (by simp) htX_int hexpX_int
  have h1 : ∫ ω, t * X ω ∂μ = t * ∫ ω, X ω ∂μ := integral_const_mul t X
  -- h : exp (∫ x, t * X x ∂μ) ≤ ∫ x, exp (t * X x) ∂μ
  have h2 : t * ∫ ω, X ω ∂μ ≤ log (∫ ω, exp (t * X ω) ∂μ) := by
    have hexp_bound : exp (t * ∫ ω, X ω ∂μ) ≤ ∫ ω, exp (t * X ω) ∂μ := h1 ▸ h
    calc t * ∫ ω, X ω ∂μ = log (exp (t * ∫ ω, X ω ∂μ)) := (log_exp _).symm
      _ ≤ log (∫ ω, exp (t * X ω) ∂μ) := log_le_log (exp_pos _) hexp_bound
  have h3 : ∫ ω, X ω ∂μ ≤ (1/t) * log (∫ ω, exp (t * X ω) ∂μ) := by
    have h2' : (∫ ω, X ω ∂μ) * t ≤ log (∫ ω, exp (t * X ω) ∂μ) := by linarith
    calc ∫ ω, X ω ∂μ = (∫ ω, X ω ∂μ) * t / t := by field_simp
      _ ≤ log (∫ ω, exp (t * X ω) ∂μ) / t := by apply div_le_div_of_nonneg_right h2' (le_of_lt ht)
      _ = (1/t) * log (∫ ω, exp (t * X ω) ∂μ) := by ring
  exact h3
