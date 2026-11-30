-- Prove2me | solution 1 for GaussianPoincare.tendsto_integral_deriv_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:20.846677+00:00
-- url     : https://prove2.me/submissions/f9c72aaa-e58a-42e1-a5a9-a0623d776d31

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
import Theorems.hex_1c.hex_05.Thm_GaussianPoincare_derivAbsToBCF_apply

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n => ∫ x, |deriv f x| ∂(rademacherLaw (n + 1)).toMeasure) atTop
      (𝓝 (∫ x, |deriv f x| ∂stdGaussianMeasure)) := by
  have h := tendsto_integral_of_tendsto_probabilityMeasure rademacherLaw_tendsto_stdGaussian
    (derivAbsToBCF hf)
  simp only [derivAbsToBCF_apply] at h
  exact h
end GaussianPoincare
