-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedAddHaar.isHaarMeasure_projMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:13:33.720932+00:00
-- url     : https://prove2.me/submissions/bac7091f-2513-4aaa-9f30-7896a3dcb16c

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_2d.hex_bf.Thm_GroundTheory_Automorphic_RestrictedAddHaar_sec_mem_box
import Theorems.hex_6b.hex_ee.Thm_GroundTheory_Automorphic_RestrictedAddHaar_proj_sec
import Theorems.hex_a1.hex_f1.Thm_GroundTheory_Automorphic_RestrictedAddHaar_continuous_proj
import Theorems.hex_0a.hex_55.Thm_GroundTheory_Automorphic_RestrictedAddHaar_isOpen_box
import Theorems.hex_83.hex_9c.Thm_GroundTheory_Automorphic_RestrictedAddHaar_isCompact_box_inter_preimage
import Theorems.hex_b1.hex_8a.Thm_GroundTheory_Automorphic_RestrictedAddHaar_projMeasure_apply
import Theorems.hex_21.hex_14.Thm_GroundTheory_Automorphic_RestrictedHaar_continuous_proj
import Theorems.hex_eb.hex_35.Thm_GroundTheory_Automorphic_RestrictedHaar_isCompact_box_inter_preimage
import Theorems.hex_84.hex_93.Thm_GroundTheory_Automorphic_RestrictedHaar_isOpen_box
import Theorems.hex_20.hex_4e.Thm_GroundTheory_Automorphic_RestrictedHaar_projMeasure_apply
import Theorems.hex_b7.hex_95.Thm_GroundTheory_Automorphic_RestrictedHaar_proj_sec
import Theorems.hex_fe.hex_bd.Thm_GroundTheory_Automorphic_RestrictedHaar_sec_mem_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedAddHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)] (C : ∀ i, AddSubgroup (G i))
variable [∀ i, TopologicalSpace (G i)]
variable [∀ i, IsTopologicalAddGroup (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]
namespace GroundTheory.Automorphic.RestrictedAddHaar
theorem _root_.solution (hCo : ∀ i, IsOpen (C i : Set (G i)))
    (hCc : ∀ i, IsCompact (C i : Set (G i))) (μ : Measure (Πʳ i, [G i, (C i : Set (G i))]))
    [μ.IsAddHaarMeasure] (T : Finset ι) : (projMeasure C μ T).IsAddHaarMeasure := by
  refine { lt_top_of_isCompact := fun K hK ↦ ?_, map_add_left_eq_self := fun a ↦ ?_,
           open_pos := fun U hU hne ↦ ?_ }
  · rw [projMeasure_apply C μ T hK.isClosed.measurableSet]
    exact (isCompact_box_inter_preimage C hCo hCc T hK).measure_lt_top
  · ext E hE
    rw [Measure.map_apply (measurable_const_add a) hE,
      projMeasure_apply C μ T (measurable_const_add a hE), projMeasure_apply C μ T hE]
    have hset : (box C T : Set (Πʳ i, [G i, (C i : Set (G i))])) ∩ proj C T ⁻¹' ((a + ·) ⁻¹' E) =
        (sec C T a + ·) ⁻¹' ((box C T : Set (Πʳ i, [G i, (C i : Set (G i))])) ∩ proj C T ⁻¹' E) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, SetLike.mem_coe, map_add, proj_sec]
      constructor
      · rintro ⟨hx, hxE⟩
        exact ⟨(box C T).add_mem (sec_mem_box C T a) hx, hxE⟩
      · rintro ⟨hx, hxE⟩
        refine ⟨?_, hxE⟩
        have := (box C T).add_mem ((box C T).neg_mem (sec_mem_box C T a)) hx
        rwa [neg_add_cancel_left] at this
    have : Fact (∀ i, IsOpen (C i : Set (G i))) := ⟨hCo⟩
    have : MeasurableAdd (Πʳ i, [G i, (C i : Set (G i))]) :=
      ⟨fun c ↦ (continuous_const_add c).measurable, fun c ↦ (continuous_add_const c).measurable⟩
    rw [hset, measure_preimage_add]
  · rw [projMeasure_apply C μ T hU.measurableSet]
    obtain ⟨a, ha⟩ := hne
    refine ((isOpen_box C hCo T).inter (hU.preimage (continuous_proj C T))).measure_ne_zero μ
      ⟨sec C T a, sec_mem_box C T a, ?_⟩
    show proj C T (sec C T a) ∈ U
    rw [proj_sec]
    exact ha
end GroundTheory.Automorphic.RestrictedAddHaar
