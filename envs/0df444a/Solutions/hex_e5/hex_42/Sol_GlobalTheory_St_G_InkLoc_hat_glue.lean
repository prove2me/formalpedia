-- Prove2me | solution 1 for GlobalTheory.St.G.InkLoc.hat_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:04:35.771579+00:00
-- url     : https://prove2.me/submissions/bbbc3446-ff4a-4295-898a-d6d5276e65e8

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlace
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlace
import Definitions.hex_8f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocal
import Theorems.hex_a5.hex_5e.Thm_GlobalTheory_St_G_InkLoc_prV_algebraMap
import Theorems.hex_c1.hex_ea.Thm_GlobalTheory_St_G_InkLoc_unit_mem
import Theorems.hex_fa.hex_c5.Thm_GlobalTheory_St_G_InkLoc_prV_sum_IE
import Theorems.hex_c1.hex_10.Thm_GlobalTheory_St_G_InkLoc_prV_sum_IE_not
import Theorems.hex_57.hex_1b.Thm_GlobalTheory_St_G_InkLoc_IE_span
import Theorems.hex_eb.hex_06.Thm_GlobalTheory_St_G_InkLoc_inv_mul_natCast
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_3a.hex_a0.Thm_GlobalTheory_St_G_mem_hat_iff_forall_loc
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open Formalism.UG.P
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.InkLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.St.G.InkLoc
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) (hL : IsLat L) {k : ℕ} (b : Fin k → Fin n → E ⊗[F] Ad F)
    (T : Set (Fin k)) (g : ℕ) (hg : g ≠ 0) {x : Fin n → E ⊗[F] Ad F} (hx : x ∈ hat F L)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ w, w ∉ S → (g : 𝓞 F) ∉ w.asIdeal)
    (h : ∀ v ∈ S, InModL (loc v L) g ((fun j => prVec v (b j)) '' T) (prVec v x)) :
    InModL (hat F L) g (b '' T) x := by
  classical
  simp only [InModL] at h ⊢
  have h' : ∀ v : HeightOneSpectrum (𝓞 F), ∃ s : Fin n → E ⊗[F] v.adicCompletion F,
      ∃ z : Fin n → E ⊗[F] v.adicCompletion F, v ∈ S →
        (s ∈ Submodule.span (intV E v) ((fun j => prVec v (b j)) '' T) ∧ z ∈ loc v L ∧
          prVec v x = s + (g : E ⊗[F] v.adicCompletion F) • z) := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨s, hs, z, hz, e⟩ := h v hv
      exact ⟨s, z, fun _ => ⟨hs, hz, e⟩⟩
    · exact ⟨0, 0, fun h => absurd h hv⟩
  choose sv zv hsz using h'
  obtain ⟨s, hs_def⟩ : ∃ s : Fin n → E ⊗[F] Ad F, s = ∑ v ∈ S, fun i => afsplitIE v (sv v i) := ⟨_, rfl⟩
  have hs : s ∈ Submodule.span (OAd F E) (b '' T) := by
    rw [hs_def]
    exact Submodule.sum_mem _ fun v hv => IE_span v b T (hsz v hv).1
  have hsw : ∀ w, prVec w s = if w ∈ S then sv w else 0 := by
    intro w
    funext i
    rw [hs_def]
    simp only [prVec, Finset.sum_apply]
    split_ifs with hw
    · exact prV_sum_IE S (fun v => sv v i) w hw
    · exact prV_sum_IE_not S (fun v => sv v i) w hw
  have hxloc := (GlobalTheory.St.G.mem_hat_iff_forall_loc F E n L hL x).mp hx
  refine ⟨s, hs, fun i => algebraMap F (E ⊗[F] Ad F) ((g : F)⁻¹) * (x i - s i), ?_, ?_⟩
  · rw [GlobalTheory.St.G.mem_hat_iff_forall_loc F E n L hL]
    intro w
    have hpz : prVec w (fun i => algebraMap F (E ⊗[F] Ad F) ((g : F)⁻¹) * (x i - s i)) =
        fun i => algebraMap F (E ⊗[F] w.adicCompletion F) ((g : F)⁻¹) * (prVec w x i - prVec w s i) := by
      funext i
      simp only [prVec, map_mul, map_sub, prV_algebraMap]
    rw [hpz, hsw w]
    split_ifs with hw
    · obtain ⟨_, hz, e⟩ := hsz w hw
      have hz' : (fun i => algebraMap F (E ⊗[F] w.adicCompletion F) ((g : F)⁻¹) * (prVec w x i - sv w i)) = zv w := by
        funext i
        have ei := congrFun e i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ei
        rw [ei, add_sub_cancel_left, ← mul_assoc, inv_mul_natCast _ g hg, one_mul]
      rw [hz']
      exact hz
    · have hz' : (fun i => algebraMap F (E ⊗[F] w.adicCompletion F) ((g : F)⁻¹) *
          (prVec w x i - (0 : Fin n → E ⊗[F] w.adicCompletion F) i)) =
          (⟨_, unit_mem w g (hS w hw)⟩ : intV E w) • prVec w x := by
        funext i
        show _ = algebraMap F (E ⊗[F] w.adicCompletion F) ((g : F)⁻¹) * prVec w x i
        rw [Pi.zero_apply, sub_zero]
      rw [hz']
      exact Submodule.smul_mem _ _ (hxloc w)
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm (g : E ⊗[F] Ad F) (algebraMap F (E ⊗[F] Ad F) ((g : F)⁻¹)),
      inv_mul_natCast _ g hg, one_mul]
    abel
end GlobalTheory.St.G.InkLoc
