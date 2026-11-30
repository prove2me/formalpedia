-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.smul_mem_UU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:33:08.381172+00:00
-- url     : https://prove2.me/submissions/795d03b6-a47b-4d7f-8040-e15dbd7b4fbf

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Theorems.hex_d1.hex_fd.Thm_GlobalTheory_LoopC_Partner_smul_coe
import Theorems.hex_5a.hex_c1.Thm_GlobalTheory_LoopC_Partner_UU_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8f.hex_80.Thm_GlobalTheory_GenericOrder_frame_mem
import Theorems.hex_e9.hex_16.Thm_P2M_GlobalTheory_GenericOrder_mem_locP__295ad0aadec0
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
theorem _root_.solution {g : ℕ} (hg : g ≠ 0) (F : LFlag S r T) (F' : LFlag S r T') (hL : IsLift Λ F) (hL' : IsLift Λ F')
    (hF : ∀ b, frame F b ∈ Λ) (hF' : ∀ b, frame F' b ∈ Λ) (hG : IsGeneric Λ g F F') {x : S.V}
    (hx : x ∈ BLat Λ F F') : (g : 𝓞 E) • x ∈ UU Λ F F' := by
  obtain ⟨ξ, -, hξ⟩ := hG
  have hM : ∀ y ∈ Mplus Λ g F F' ξ, (g : 𝓞 E) • y ∈ UU Λ F F' := by
    have : Mplus Λ g F F' ξ ≤ (UU Λ F F').comap (LinearMap.lsmul (𝓞 E) S.V (g : 𝓞 E)) := by
      rw [UU_eq]
      refine Submodule.span_le.2 ?_
      rintro y ((hy | hy) | ⟨b, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left hy))
      · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span hy)))
      · have hg' : (g : E) ≠ 0 := Nat.cast_ne_zero.2 hg
        have e : ((g : 𝓞 E) : E) = (g : E) := by simp
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.lsmul_apply]
        beta_reduce
        rw [← smul_coe, e, smul_smul, mul_inv_cancel₀ hg', one_smul]
        refine Submodule.sub_mem _ (Submodule.mem_sup_right (GenericOrder.frame_mem Λ F' hL' hF' b))
          (Submodule.sum_mem _ fun a _ => ?_)
        rw [smul_coe]
        exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (GenericOrder.frame_mem Λ F hL hF a))
    exact fun y hy => this hy
  let J : Ideal (𝓞 E) := (UU Λ F F').comap (LinearMap.toSpanSingleton (𝓞 E) S.V ((g : 𝓞 E) • x))
  by_contra h1
  have hne : J ≠ ⊤ := fun e => h1 (by simpa [J] using (e ▸ Submodule.mem_top : (1 : 𝓞 E) ∈ J))
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
  let P : HeightOneSpectrum (𝓞 E) :=
    ⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField E)⟩
  haveI := P.isPrime
  have hxl : x ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (BLat Λ F F') :=
    (GenericOrder.mem_locP' _ _ _).2 ⟨1, (Ideal.ne_top_iff_one _).1 P.isPrime.ne_top, by simpa using hx⟩
  by_cases hP : (g : 𝓞 E) ∈ P.asIdeal
  · rw [(hξ P).1 hP, GenericOrder.mem_locP'] at hxl
    obtain ⟨s, hs, hsx⟩ := hxl
    refine hs (hJm ?_)
    change s • (g : 𝓞 E) • x ∈ UU Λ F F'
    rw [smul_comm]
    exact hM _ hsx
  · rw [(hξ P).2 hP, GenericOrder.mem_locP'] at hxl
    obtain ⟨s, hs, hsx⟩ := hxl
    refine hs (hJm ?_)
    change s • (g : 𝓞 E) • x ∈ UU Λ F F'
    rw [smul_comm]
    exact Submodule.smul_mem _ _ hsx
end GlobalTheory.LoopC.Partner
