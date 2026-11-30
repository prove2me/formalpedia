-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.mvInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:32:11.846359+00:00
-- url     : https://prove2.me/submissions/8cc1d9e5-ce29-4bbe-8445-90f902b4ee2e

import Definitions.hex_59.hex_37.Def_ReciprocityTheory_L2DbarEstimates_JacobianInterpolationStatement
import Definitions.hex_bb.hex_7a.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_Imports
import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
import Theorems.hex_d2.hex_a7.Thm_ReciprocityTheory_L2DbarEstimates_extNull
import Theorems.hex_96.hex_3e.Thm_ReciprocityTheory_L2DbarEstimates_C_extNull
import Theorems.hex_e8.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_C_mvPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
open MeasureTheory Metric Filter Topology
open scoped ENNReal
namespace ReciprocityTheory.L2DbarEstimates
theorem _root_.solution (n : ℕ) : MVIntStatement n := by
  intro hn s
  rw [← C.mvPow n s hn]
  have h0 : volume ({0} : Set (V n)) = 0 := by
    let i : Fin n := ⟨0, hn⟩
    have hF : DifferentiableOn ℂ (fun z : V n => z i) (Metric.ball 0 1) :=
      (EuclideanSpace.proj i : V n →L[ℂ] ℂ).differentiable.differentiableOn
    have hne : ∃ z ∈ Metric.ball (0 : V n) 1, (fun z : V n => z i) z ≠ 0 := by
      refine ⟨EuclideanSpace.single i (1 / 2 : ℂ), ?_, ?_⟩
      · norm_num [Metric.mem_ball, EuclideanSpace.norm_single]
      · norm_num [EuclideanSpace.single_apply]
    have hnull := C.extNull n 0 1 _ hF hne
    apply measure_mono_null _ hnull
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst hz
    simp
  have hae : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : V n) 1)),
      ENNReal.ofReal ‖z‖ ^ (-2 * s) = ENNReal.ofReal (‖z‖ ^ (-2 * s)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 h0] with z hz
    have hz' : z ≠ 0 := by simpa using hz
    exact ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hz')
  rw [lintegral_congr_ae hae]
  have hm : AEStronglyMeasurable (fun z : V n => ‖z‖ ^ (-2 * s))
      (volume.restrict (Metric.ball (0 : V n) 1)) :=
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : V n) 1)] fun z : V n => ‖z‖ ^ (-2 * s) :=
    Filter.Eventually.of_forall fun z => by positivity
  constructor
  · intro h
    exact ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 h⟩
  · intro h
    exact (hasFiniteIntegral_iff_ofReal hnn).1 h.2
end ReciprocityTheory.L2DbarEstimates
