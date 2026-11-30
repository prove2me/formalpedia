-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.exists_partner_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:27:09.666621+00:00
-- url     : https://prove2.me/submissions/87f3e0b7-39b7-4152-b937-ef6736fe6c49

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Theorems.hex_b4.hex_02.Thm_GlobalTheory_LoopC_Partner_comp_eq_zero
import Theorems.hex_d1.hex_fd.Thm_GlobalTheory_LoopC_Partner_smul_coe
import Theorems.hex_0f.hex_96.Thm_GlobalTheory_LoopC_Partner_half_le
import Theorems.hex_5a.hex_c1.Thm_GlobalTheory_LoopC_Partner_UU_eq
import Theorems.hex_21.hex_f1.Thm_GlobalTheory_LoopC_Partner_UUE_eq
import Theorems.hex_f7.hex_a4.Thm_GlobalTheory_LoopC_Partner_smul_mem_UU
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_3f.hex_d0.Thm_Reformulated_AutPerF_CK_smul_coe
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V}
namespace GlobalTheory.LoopC.Partner
theorem _root_.solution {g : ℕ} (hg : g ≠ 0) (F : LFlag S r T) (F' F'' : LFlag S r T')
    (β : S.V ≃ₗ[E] S.V) (hL : IsLift Λ F) (hL' : IsLift Λ F') (hL'' : IsLift Λ F'')
    (hF : ∀ b, frame F b ∈ Λ) (hF' : ∀ b, frame F' b ∈ Λ) (hF'' : ∀ b, frame F'' b ∈ Λ) (hG : Gval F F'' ≠ 0)
    (hgen : IsGeneric Λ g F F'') (hp : IsPair Λ F F' F'' β g) {x : S.V} (hx : x ∈ Λ) (hxT : x ∈ Th Λ F F' F'' β) :
    ∃ y ∈ Thp Λ F F'', x - y ∈ Xsp F := by
  obtain ⟨⟨x, y⟩, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩ := hxT
  change x ∈ Λ at hx
  change x ∈ Hp Λ F F' at h1
  change y ∈ Hp Λ F F'' at h2
  change x - y ∈ Xsp F at h3
  change β x - y ∈ Xsp F'' at h4
  refine ⟨y, ⟨?_, h2⟩, h3⟩
  rw [Hp, UUE_eq F F' hL hL' hF hF', mem_orth_iff] at h1
  have hN := (hp.2.2.2 x ⟨hx, (mem_orth_iff _ _).2 fun w hw => h1 w (Submodule.mem_sup_right (Submodule.mem_sup_left hw))⟩
    x ⟨hx, (mem_orth_iff _ _).2 fun w hw => h1 w (Submodule.mem_sup_left (Submodule.mem_sup_left hw))⟩).1 (by simp)
  obtain ⟨_, hs, x'', hx'', e⟩ := Submodule.mem_sup.1 hN
  obtain ⟨t, ht, x', hx', rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ Λ, (g : 𝓞 E) • l = t := by
    rw [Submodule.ideal_span_singleton_smul] at ht
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ht
  have e1 : (g : 𝓞 E) • l = (x - y - x') + (-(β x - y) - x'') := by
    linear_combination (norm := module) e
  have a1 : x - y - x' ∈ Xplus F := Submodule.mem_sup_left ((Xsp F).sub_mem h3 hx'.2)
  have a2 : -(β x - y) - x'' ∈ Xplus F'' := Submodule.mem_sup_left ((Xsp F'').sub_mem ((Xsp F'').neg_mem h4) hx''.2)
  have hlB : l ∈ BLat Λ F F'' := by
    refine ⟨hl, ?_⟩
    change l ∈ UUE Λ F F''
    rw [UUE_eq F F'' hL hL'' hF hF'']
    have := Submodule.smul_mem _ (g : E)⁻¹ (Submodule.add_mem_sup a1 a2)
    have e2 : ((g : 𝓞 E) : E) = (g : E) := by simp
    rwa [← e1, ← smul_coe, e2, inv_smul_smul₀ (Nat.cast_ne_zero.2 hg)] at this
  have hU := smul_mem_UU hg F F'' hL hL'' hF hF'' hgen hlB
  rw [UU_eq] at hU
  obtain ⟨p, hp1, q, hq1, e3⟩ := Submodule.mem_sup.1 hU
  have hp2 := half_le F hL hp1
  have hq2 := half_le F'' hL'' hq1
  have := (comp_eq_zero F.fl F''.fl hG (Submodule.sub_mem _ a1 hp2.2) (Submodule.sub_mem _ a2 hq2.2) (by
    have : x - y - x' - p + (-(β x - y) - x'' - q) = 0 := by
      linear_combination (norm := module) -e1 - e3
    intro w _
    rw [this, map_zero])).1
  have e4 : y = x - x' - p := by linear_combination (norm := module) -this
  rw [e4]
  exact Λ.sub_mem (Λ.sub_mem hx hx'.1) hp2.1
end GlobalTheory.LoopC.Partner
