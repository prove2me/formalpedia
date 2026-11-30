-- Prove2me | solution 1 for GaussianPoincare.tendsto_integral_of_tendsto_probabilityMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:14:42.290464+00:00
-- url     : https://prove2.me/submissions/92bce2a9-5619-42fc-a619-5e13d8b88bc8

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : Tendsto μs atTop (𝓝 μ)) (g : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ x, g x ∂(μs n).toMeasure) atTop (𝓝 (∫ x, g x ∂μ.toMeasure)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h
  exact h g
end GaussianPoincare
