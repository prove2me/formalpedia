-- Prove2me | solution 1 for GlobalTheory.RowsOrb.rows_eq_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:34.358045+00:00
-- url     : https://prove2.me/submissions/8d2ccece-30e7-474c-bec6-4f69fc3e84e2

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
import Theorems.hex_4c.hex_90.Thm_GlobalTheory_RowsOrb_Uniq_P_apply
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_RowsOrb_Uniq_dual_symm
import Theorems.hex_17.hex_6d.Thm_GlobalTheory_RowsOrb_Uniq_P_mem
import Theorems.hex_7b.hex_8d.Thm_GlobalTheory_RowsOrb_Uniq_P_P
import Theorems.hex_50.hex_3e.Thm_GlobalTheory_RowsOrb_Uniq_pi_mem
import Theorems.hex_bf.hex_89.Thm_GlobalTheory_RowsOrb_Uniq_gam_iso
import Theorems.hex_c1.hex_c1.Thm_GlobalTheory_RowsOrb_Uniq_gam_e
import Theorems.hex_db.hex_7c.Thm_GlobalTheory_RowsOrb_Uniq_gam_f
import Theorems.hex_45.hex_e9.Thm_GlobalTheory_RowsOrb_Uniq_gam_orth
import Theorems.hex_18.hex_5e.Thm_GlobalTheory_RowsOrb_Uniq_gam_inj
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_RowsOrb_Uniq_hh
import Theorems.hex_da.hex_e3.Thm_GlobalTheory_RowsOrb_Uniq_hnd
import Theorems.hex_fa.hex_61.Thm_GlobalTheory_RowsOrb_Uniq_lmap_char
import Theorems.hex_37.hex_48.Thm_GlobalTheory_RowsOrb_Uniq_map_latSpan
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_31.hex_d1.Thm_GlobalTheory_RowsOrb_zb_coe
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowsOrb.Uniq
namespace GlobalTheory.RowsOrb
theorem _root_.solution : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word),
    GlobalTheory.TypeAsm.Std D large₂ → ∀ Λ₁ ∈ Y.what₂ u, ∀ Λ₂ ∈ Y.what₂ u, ∀ g : GlobalTheory.RowsOrb.Gz X u,
      g • GlobalTheory.RowsOrb.Lmap X u Λ₁ = GlobalTheory.RowsOrb.Lmap X u Λ₂ → Λ₁ = Λ₂ := by
  intro D large₂ X Y u _ Λ₁ h1 Λ₂ h2 g hg
  obtain ⟨f1, L1, hff1, hd1, hL1, hz1, hΛ1⟩ := Y.split u Λ₁ h1
  obtain ⟨f2, L2, hff2, hd2, hL2, hz2, hΛ2⟩ := Y.split u Λ₂ h2
  simp only [HidaSetting.Fu_e, HidaSetting.flagZVector] at hd1 hL1 hz1 hΛ1 hd2 hL2 hz2 hΛ2
  have hdY := dual_symm hh X.ef
  have hd1' := dual_symm hh hd1
  have hcod : ∀ v, P (VS D).hT X.eX X.fY (pi (VS D).hT X.eX f1 v) ∈ GlobalTheory.RowsOrb.Wb X :=
    fun v a => P_mem X.ee hdY (fun b => (pi_mem X.ee hff1 hd1 hd1' v b).1) a
  have hiso := gam_iso hh X.ee (fun v hv a => (hv a).1) hff1 hd1 hff2 hd2 hcod g.1.1 (fun x y => g.1.2 x y)
  let γ := LinearEquiv.ofInjectiveEndo _ (gam_inj hnd hiso)
  have hγ : ∀ v, γ v = gam (VS D).hT X.eX X.fY f1 f2 (GlobalTheory.RowsOrb.Wb X) hcod g.1.1 v := fun v => rfl
  have hP2 := dual_symm hh hd2
  have hγe : ∀ b, γ (X.eX b) = X.eX b := fun b => by rw [hγ]; exact gam_e hh X.ee hd1 hcod _ b
  have hγf : ∀ b, γ (f1 b) = f2 b := fun b => by rw [hγ]; exact gam_f hh hff1 hd1 hcod _ b
  have hz : γ (X.zu u) = X.zu u := by
    obtain ⟨hm, hgz⟩ := gam_orth hcod g.1.1 (hL1 _ hz1)
    have hPz : P (VS D).hT X.eX X.fY (X.zu u) = X.zu u := by
      rw [P_apply]; simp [(X.zu_orth u _).2]
    have e1 : (⟨P (VS D).hT X.eX X.fY (X.zu u), hm⟩ : GlobalTheory.RowsOrb.Wb X) = GlobalTheory.RowsOrb.zb X u := Subtype.ext hPz
    have hs : (g.1.1 : GlobalTheory.RowsOrb.Wb X ≃ₗ[D.host.E] GlobalTheory.RowsOrb.Wb X) (GlobalTheory.RowsOrb.zb X u) = GlobalTheory.RowsOrb.zb X u := g.2
    rw [hγ, hgz, e1, hs, GlobalTheory.RowsOrb.zb_coe, P_apply]
    simp [(hL2 _ hz2 _).2]
  have hγL : Submodule.map ((γ : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E)) L1 = L2 := by
    ext v
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨hm, hgl⟩ := gam_orth hcod g.1.1 (hL1 l hl)
      have hin : (⟨_, hm⟩ : GlobalTheory.RowsOrb.Wb X) ∈ GlobalTheory.RowsOrb.Lmap X u Λ₁ :=
        (lmap_char X u Λ₁ _ _ hd1 hL1 hΛ1 _).2 ⟨l, hl, rfl⟩
      have hin2 : g.1.1 ⟨_, hm⟩ ∈ GlobalTheory.RowsOrb.Lmap X u Λ₂ := by
        rw [← hg]; exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨_, hin, rfl⟩
      obtain ⟨l2, hl2, hPl2⟩ := (lmap_char X u Λ₂ _ _ hd2 hL2 hΛ2 _).1 hin2
      rw [hγ, hgl, ← hPl2, P_P hP2, P_apply]
      simpa [(hL2 l2 hl2 _).2] using hl2
    · intro hv
      have hm : P (VS D).hT X.eX X.fY v ∈ GlobalTheory.RowsOrb.Wb X :=
        fun a => P_mem X.ee hdY (fun b => (hL2 v hv b).1) a
      have hin2 : (⟨_, hm⟩ : GlobalTheory.RowsOrb.Wb X) ∈ GlobalTheory.RowsOrb.Lmap X u Λ₂ :=
        (lmap_char X u Λ₂ _ _ hd2 hL2 hΛ2 _).2 ⟨v, hv, rfl⟩
      rw [← hg] at hin2
      obtain ⟨b, hb, hgb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hin2
      obtain ⟨l1, hl1, hPl1⟩ := (lmap_char X u Λ₁ _ _ hd1 hL1 hΛ1 _).1 hb
      refine ⟨l1, hl1, ?_⟩
      obtain ⟨hm1, hgl1⟩ := gam_orth hcod g.1.1 (hL1 l1 hl1)
      have e1 : (⟨_, hm1⟩ : GlobalTheory.RowsOrb.Wb X) = b := Subtype.ext hPl1
      have hgb' : g.1.1 b = ⟨_, hm⟩ := hgb
      rw [hγ, hgl1, e1, hgb']
      show P (VS D).hT X.eX f2 (P (VS D).hT X.eX X.fY v) = v
      rw [P_P hP2, P_apply]
      simp [(hL2 v hv _).2]
  have hstab : γ ∈ stabF D (X.Fu u) := by
    refine ⟨fun x y => hiso x y, fun j => ?_, ?_⟩
    · simp only [Formalism.MainNotions.S.FlagG.Xa, HidaSetting.Fu_e]
      rw [Submodule.map_span, Set.image_image]
      simp only [LinearEquiv.coe_coe, hγe]
    · rw [HidaSetting.flagZVector]; exact hz
  have hmap : Formalism.HermitianLatticesTheory.gmap γ Λ₁ = Λ₂ := by
    unfold Formalism.HermitianLatticesTheory.gmap
    rw [hΛ1, hΛ2, Submodule.map_sup, Submodule.map_sup, map_latSpan, map_latSpan, hγL]
    simp only [hγe, hγf]
  have hR := Y.rowsOK u
  refine (hR.2 Λ₂ (hR.1 Λ₂ h2)).unique ⟨h1, γ, hstab, hmap⟩ ⟨h2, 1, ?_, ?_⟩
  · refine ⟨fun x y => rfl, fun j => ?_, rfl⟩
    simp
  · ext v; simp [Formalism.HermitianLatticesTheory.gmap]
end GlobalTheory.RowsOrb
