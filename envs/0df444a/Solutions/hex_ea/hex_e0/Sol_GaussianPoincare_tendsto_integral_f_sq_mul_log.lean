-- Prove2me | solution 1 for GaussianPoincare.tendsto_integral_f_sq_mul_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:27:49.513443+00:00
-- url     : https://prove2.me/submissions/72e98f5e-9e6d-458b-b925-e308833cc3d0

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_7f.hex_38.Thm_GaussianPoincare_rademacherLaw_tendsto_stdGaussian
import Theorems.hex_f5.hex_26.Thm_GaussianPoincare_tendsto_integral_of_tendsto_probabilityMeasure
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n => ∫ x, (f x)^2 * Real.log ((f x)^2) ∂(rademacherLaw (n + 1)).toMeasure) atTop
      (𝓝 (∫ x, (f x)^2 * Real.log ((f x)^2) ∂stdGaussianMeasure)) := by
  have h := tendsto_integral_of_tendsto_probabilityMeasure rademacherLaw_tendsto_stdGaussian
    (compactlySupportedSqMulLogToBCF hf)
  simp only [compactlySupportedSqMulLogToBCF_apply] at h
  exact h
end GaussianPoincare
