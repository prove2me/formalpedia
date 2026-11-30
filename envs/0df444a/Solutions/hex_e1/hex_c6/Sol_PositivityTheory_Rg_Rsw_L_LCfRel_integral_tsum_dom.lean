-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LCfRel.integral_tsum_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:45.195874+00:00
-- url     : https://prove2.me/submissions/b410e1f1-1b95-4d29-959b-2305f90d9d89

import Mathlib
import Definitions.hex_2f.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCfRelA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric Complex
open scoped Topology NNReal ENNReal Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCfRel
namespace PositivityTheory.Rg.Rsw.L.LCfRel
theorem _root_.solution {ι α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (F : ι → α → ℂ) (u : ι → ℝ) (hu : Summable u) (hF : ∀ i a, ‖F i a‖ ≤ u i)
    (hm : ∀ i, AEStronglyMeasurable (F i) μ) :
    ∫ a, ∑' i, F i a ∂μ = ∑' i, ∫ a, F i a ∂μ := by
  have hs := hu.countable_support
  have : Countable (Function.support u) := hs.to_subtype
  have h0 : ∀ i, i ∉ Function.support u → ∀ a, F i a = 0 := fun i hi a => by
    have : u i = 0 := Function.notMem_support.1 hi
    exact norm_le_zero_iff.1 (this ▸ hF i a)
  have e1 : ∀ a, ∑' i, F i a = ∑' i : Function.support u, F i a := fun a =>
    (tsum_subtype_eq_of_support_subset fun i hi => by_contra fun h => hi (h0 i h a)).symm
  have e2 : ∑' i, ∫ a, F i a ∂μ = ∑' i : Function.support u, ∫ a, F i a ∂μ :=
    (tsum_subtype_eq_of_support_subset fun i hi => by_contra fun h => hi (by simp [h0 i h])).symm
  simp_rw [e1, e2]
  have hI : ∀ i, Integrable (F i) μ := fun i => Integrable.of_bound (hm i) (u i) (ae_of_all _ (hF i))
  refine (integral_tsum_of_summable_integral_norm (ι := Function.support u) (F := fun i a => F i a) (fun i => hI i) ?_).symm
  refine ((hu.subtype _).mul_right (μ.real Set.univ)).of_nonneg_of_le
    (fun i => integral_nonneg fun _ => norm_nonneg _) fun i => ?_
  calc ∫ a, ‖F i a‖ ∂μ ≤ ∫ _, u i ∂μ := integral_mono (hI i).norm (integrable_const _) fun a => hF i a
    _ = u i * μ.real Set.univ := by simp [mul_comm]
end PositivityTheory.Rg.Rsw.L.LCfRel
