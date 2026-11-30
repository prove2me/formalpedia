-- Prove2me | solution 1 for GaussianPoincare.tendsto_entropy_f_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:28:26.561776+00:00
-- url     : https://prove2.me/submissions/662f2948-05eb-4767-a651-34718bdd8d30

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_7a.hex_4e.Thm_GaussianPoincare_tendsto_integral_f_sq
import Theorems.hex_ea.hex_e0.Thm_GaussianPoincare_tendsto_integral_f_sq_mul_log

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n => LogSobolev.entropy (rademacherLaw (n + 1)).toMeasure (fun x => (f x)^2))
      atTop (𝓝 (LogSobolev.entropy stdGaussianMeasure (fun x => (f x)^2))) := by
  -- Entropy = ∫ f² log f² - (∫ f²) log (∫ f²)
  -- Both terms converge separately
  unfold LogSobolev.entropy
  -- Term 1: ∫ f² log f² converges
  have h1 : Tendsto (fun n => ∫ x, (f x)^2 * Real.log ((f x)^2) ∂(rademacherLaw (n + 1)).toMeasure)
      atTop (𝓝 (∫ x, (f x)^2 * Real.log ((f x)^2) ∂stdGaussianMeasure)) :=
    tendsto_integral_f_sq_mul_log hf
  -- Term 2: ∫ f² converges
  have h2 : Tendsto (fun n => ∫ x, (f x)^2 ∂(rademacherLaw (n + 1)).toMeasure)
      atTop (𝓝 (∫ x, (f x)^2 ∂stdGaussianMeasure)) :=
    tendsto_integral_f_sq hf
  -- Term 3: (∫ f²) * log(∫ f²) converges (composition of h2 with continuous function x * log x)
  have h3 : Tendsto (fun n => (∫ x, (f x)^2 ∂(rademacherLaw (n + 1)).toMeasure) *
      Real.log (∫ x, (f x)^2 ∂(rademacherLaw (n + 1)).toMeasure))
      atTop (𝓝 ((∫ x, (f x)^2 ∂stdGaussianMeasure) * Real.log (∫ x, (f x)^2 ∂stdGaussianMeasure))) := by
    -- Use that x * log x is continuous, so g(aₙ) → g(a) when aₙ → a
    exact Real.continuous_mul_log.continuousAt.tendsto.comp h2
  -- Combine: entropy = term1 - term3
  exact h1.sub h3
end GaussianPoincare
