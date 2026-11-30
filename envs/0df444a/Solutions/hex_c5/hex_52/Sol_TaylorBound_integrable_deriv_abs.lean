-- Prove2me | solution 1 for TaylorBound.integrable_deriv_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:22:38.407162+00:00
-- url     : https://prove2.me/submissions/21a39144-9c8e-499a-80f4-d16489bb6ed8

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Theorems.hex_76.hex_4c.Thm_EfronSteinApp_measurable_rademacherSumProd


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
namespace TaylorBound
theorem _root_.solution (n : ℕ) {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Integrable (fun x : RademacherSpace n => |deriv f (rademacherSumProd n x)|)
      (rademacherProductMeasure n) := by
  have hcont := deriv_continuous_of_compactlySupported hf
  have hsupp := deriv_hasCompactSupport hf
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
  apply Integrable.abs
  apply Integrable.of_bound
    (hcont.aestronglyMeasurable.comp_aemeasurable
      (measurable_rademacherSumProd n).aemeasurable)
    C (ae_of_all _ (fun x => hC _))
end TaylorBound
