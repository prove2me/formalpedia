-- Prove2me | solution 1 for LateralTheory.E.LeafExcPf.LeafMono_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:46:00.852341+00:00
-- url     : https://prove2.me/submissions/1079b3f8-43ec-40ae-a54f-20caee83b088

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
import Definitions.hex_ee.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfConePush
import Theorems.hex_e7.hex_80.Thm_LateralTheory_E_LeafExcPf_free_mono
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf
variable (R : Type) [CommRing R]
namespace LateralTheory.E.LeafExcPf
theorem _root_.solution : LeafMono := by
  intro R _ E E' f _ n
  have hlev : ∀ p : ℕ, Mono (f.app (op (SimplexCategory.mk p))) := fun p =>
    (NatTrans.mono_iff_mono_app f).1 ‹_› _
  change Mono (HomologicalComplex.extendMap ((chainsN R).map f) ComplexShape.embeddingDownNat |>.f n)
  by_cases h : ∃ p : ℕ, ComplexShape.embeddingDownNat.f p = n
  · obtain ⟨p, hp⟩ := h
    rw [HomologicalComplex.extendMap_f _ _ hp]
    have : Mono (((chainsN R).map f).f p) := by
      change Mono ((free R).map (f.app (op (SimplexCategory.mk p))))
      exact free_mono R _
    infer_instance
  · simp only [not_exists] at h
    have hz := HomologicalComplex.isZero_extend_X ((chainsN R).obj E) ComplexShape.embeddingDownNat n h
    exact ⟨fun g k _ => hz.eq_of_tgt g k⟩
end LateralTheory.E.LeafExcPf
