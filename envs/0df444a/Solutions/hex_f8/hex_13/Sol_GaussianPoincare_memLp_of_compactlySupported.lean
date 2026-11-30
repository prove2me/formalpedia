-- Prove2me | solution 1 for GaussianPoincare.memLp_of_compactlySupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:23:47.529995+00:00
-- url     : https://prove2.me/submissions/b81eb0fd-35a1-4134-9bc2-85907c929efb

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_b0.hex_89.Thm_EfronSteinApp_CompactlySupportedSmooth_bounded
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := hf.bounded
  refine memLp_of_bounded (a := -C) (b := C) ?_ hf.continuous.aestronglyMeasurable 2
  refine ae_of_all _ (fun x => ?_)
  simp only [Set.mem_Icc]
  have h := hC x
  rw [Real.norm_eq_abs] at h
  have habs := abs_le.mp h
  exact ⟨habs.1, habs.2⟩
end GaussianPoincare
