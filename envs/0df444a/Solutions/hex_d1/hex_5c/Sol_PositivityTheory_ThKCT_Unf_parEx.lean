-- Prove2me | solution 1 for PositivityTheory.ThKCT.Unf.parEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:29:58.941293+00:00
-- url     : https://prove2.me/submissions/ddbc609c-8598-452e-84e8-80711070028c

import Definitions.hex_ee.hex_11.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfParH
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
import Theorems.hex_d6.hex_56.Thm_PositivityTheory_ThKCT_Unf_fc_cols
import Theorems.hex_44.hex_56.Thm_PositivityTheory_ThKCT_Unf_conjEx
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_7a.Thm_Formalism_FN_WDiv_exists_eps
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_29.hex_28.Thm_GlobalTheory_AdelicU_Supp_compFin_singleTens_self
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_AdelicU_Supp_compInf_singleTens
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_bc.hex_cb.Thm_GlobalTheory_FockBasisMatrix_isUnit_det
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_87.hex_4e.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_hyp_inv
import Theorems.hex_58.hex_01.Thm_PositivityTheory_ThKCT_Fr_IsFr_ad
import Theorems.hex_c1.hex_ad.Thm_PositivityTheory_ThKCT_Fr_IsFr_ext
import Theorems.hex_b4.hex_1c.Thm_PositivityTheory_ThKCT_Fr_IsFr_indep
import Theorems.hex_0e.hex_72.Thm_PositivityTheory_ThKCT_Fr_IsFr_isUnit_det
import Theorems.hex_76.hex_73.Thm_PositivityTheory_ThKCT_Fr_det_ne
import Theorems.hex_ba.hex_ed.Thm_PositivityTheory_ThKCT_Fr_eps_sq
import Theorems.hex_0c.hex_be.Thm_PositivityTheory_ThKCT_Fr_exists_eps
import Theorems.hex_80.hex_68.Thm_PositivityTheory_ThKCT_Fr_form_eps
import Theorems.hex_25.hex_d1.Thm_PositivityTheory_ThKCT_Fr_isFr
import Theorems.hex_27.hex_f2.Thm_PositivityTheory_ThKCT_Fr_mat_inj
import Theorems.hex_09.hex_dd.Thm_PositivityTheory_ThKCT_Fr_mat_one
import Theorems.hex_c8.hex_b4.Thm_PositivityTheory_ThKCT_Fr_mem_unip
import Theorems.hex_60.hex_b1.Thm_PositivityTheory_ThKCT_Unf_Par_transport
import Theorems.hex_84.hex_39.Thm_PositivityTheory_ThKCT_Unf_parH
import Theorems.hex_6a.hex_57.Thm_PositivityTheory_ThKF_exists_scale
import Theorems.hex_cd.hex_dd.Thm_PositivityTheory_ThKG_Tow_Levi_IsFr_isUnit_det
import Theorems.hex_2a.hex_a6.Thm_PositivityTheory_ThKG_Tow_Levi_isFr
import Theorems.hex_cf.hex_45.Thm_PositivityTheory_ThKG_Tow_Levi_sig_sig
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.Supp.compFin_singleTens_self
attribute [local simp] GlobalTheory.AdelicU.Supp.compInf_singleTens
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKCT.Fr PositivityTheory.PlacePermOperatorBicommutantSpan
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.SW (hypJ)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
namespace PositivityTheory.ThKCT.Unf
theorem _root_.solution (hB : B.IsGood σ) (hY : Y.IsHerm σ B r s ∨ Y.IsSkew σ B r s) (hH : H.IsAdapted σ B Y Y₁ i₀ i₁) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SecondCountableTopology N) (_ : MeasurableSpace N) (_ : BorelSpace N)
      (μN : Measure N) (_ : SigmaFinite μN) (_ : IsFiniteMeasureOnCompacts μN) (nn : N → UA σ Y.J)
      (ι : UA σ Y₁.J →* UA σ Y.J) (mm : (AE F E)ˣ →* UA σ Y.J) (χ : (AE F E)ˣ →* ℝ≥0),
      Par μN nn ι mm χ ∧ (∀ a, χ a * absE F E a ^ (n₁ + 1) = 1) ∧ (∀ u, u ∈ unip σ Y H ↔ ∃ p, u = nn p) ∧
      (∀ t g, IsLevi H t g (ι g * mm t)) ∧ (∀ p, ∃ R : N → N, MeasurePreserving R μN μN ∧ ∀ x, nn x * nn p = nn (R x)) ∧
      ∃ C : Set N, IsCompact C ∧ ∀ p, ∃ q, nn q ∈ ratU σ Y.J ∧ ∃ p' ∈ C, nn q * nn p = nn p' := by
  have hσ := hB.cm
  have hss := PositivityTheory.ThKG.Tow.Levi.sig_sig hσ
  obtain rfl := hH.rank
  obtain ⟨ε, hε, -⟩ := exists_eps hY
  obtain ⟨ε', A', hfr⟩ := isFr hB hY hH
  have hd : IsUnit Y₁.J.det := hfr.isUnit_det (det_ne hY).isUnit
  obtain ⟨ξ, hξ, hξs⟩ := PositivityTheory.ThKF.exists_scale hσ ε
  have hsξ : σ ξ ≠ 0 := (map_ne_zero σ).2 hξ
  have h1 : ∀ i j, σ (Y₁.J j i) = ((ε : ℤ) : E) * Y₁.J i j := fun i j => by
    have e : ∀ i j, Y₁.J i j = form σ Y.J (fun k => H.ι k i) (fun k => H.ι k j) := fun i j => by
      rw [← hH.gram, Matrix.mul_assoc]; rfl
    rw [e, e, form_eps hss hε]
  have hJ : HeckeCharacterZeroLocus.SiegelWeilU.IsHermND σ (ξ • Y₁.Jᵀ) := by
    refine ⟨fun i j => ?_, ?_⟩
    · simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, map_mul, hξs, h1 j i]
      linear_combination (ξ * Y₁.J j i) * eps_sq (E := E) ε
    · rw [Matrix.det_smul, Matrix.det_transpose]
      exact mul_ne_zero (pow_ne_zero _ hξ) hd.ne_zero
  set y' : Fin (n₁ + 2) → E := (σ ξ)⁻¹ • H.y with hy'
  have hA : ξ • ((fc H.x y' H.ι)ᵀ * Y.J * (fc H.x y' H.ι).map σ)ᵀ = hypJ (ξ • Y₁.Jᵀ) := by
    have col : ∀ j, (fun i => H.ι i j) = H.ι *ᵥ Pi.single j 1 := fun j => by ext i; simp
    have l1 : ∀ (c : E) x y, form σ Y.J (c • x) y = c * form σ Y.J x y := fun c x y => smul_dotProduct _ _ _
    have l2 : ∀ (c : E) x y, form σ Y.J x (c • y) = σ c * form σ Y.J x y := fun c x y => by
      simp only [form, dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have z : ∀ x y, form σ Y.J x y = 0 → form σ Y.J y x = 0 := fun x y h => by
      rw [← hss (form σ Y.J y x), form_eps hss hε, h, mul_zero, map_zero]
    have yx : form σ Y.J H.y H.x = ((ε : ℤ) : E) := by
      rw [← hss (form σ Y.J H.y H.x), form_eps hss hε, hH.xy, mul_one, map_intCast]
    have o1 : ∀ j, form σ Y.J (fun i => H.ι i j) H.x = 0 := fun j => by rw [col]; exact (hH.orth _).1
    have o2 : ∀ j, form σ Y.J (fun i => H.ι i j) y' = 0 := fun j => by rw [col, hy', l2, (hH.orth _).2, mul_zero]
    ext a b
    have ent : (ξ • ((fc H.x y' H.ι)ᵀ * Y.J * (fc H.x y' H.ι).map σ)ᵀ) a b =
        ξ * form σ Y.J (fun i => fc H.x y' H.ι i b) (fun i => fc H.x y' H.ι i a) := by rw [Matrix.mul_assoc]; rfl
    rw [ent]
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a <;>
      refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun b => ?_) b) b
    · exact mul_eq_zero_of_right _ hH.xx
    · show ξ * form σ Y.J y' H.x = 1
      rw [hy', l1, yx, ← mul_assoc, mul_right_comm, mul_comm ξ, ← hξs, mul_inv_cancel₀ hsξ]
    · exact mul_eq_zero_of_right _ (o1 _)
    · show ξ * form σ Y.J H.x y' = 1
      rw [hy', l2, hH.xy, map_inv₀, hss, mul_one, mul_inv_cancel₀ hξ]
    · show ξ * form σ Y.J y' y' = 0
      rw [hy', l1, l2, hH.yy, mul_zero, mul_zero, mul_zero]
    · exact mul_eq_zero_of_right _ (o2 _)
    · exact mul_eq_zero_of_right _ (z _ _ (o1 _))
    · exact mul_eq_zero_of_right _ (z _ _ (o2 _))
    · show _ = ξ * Y₁.J b a
      rw [← hH.gram, Matrix.mul_assoc]; rfl
  have hu : IsUnit (fc H.x y' H.ι) := by
    have e := congrArg Matrix.det hA
    have e2 := Matrix.isUnit_det_of_left_inverse (hyp_inv (Matrix.nonsing_inv_mul _ (Ne.isUnit hJ.2)))
    rw [← e, Matrix.det_smul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e2
    exact (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right e2)))
  obtain ⟨Φ, p1, p2⟩ := conjEx hσ hξ hu.unit hA
  obtain ⟨Ψ, q1, -⟩ := conjEx (J := Y₁.J) hσ hξ 1 (J' := ξ • Y₁.Jᵀ) (by simp [Matrix.map_one _ (map_zero σ) (map_one σ)])
  obtain ⟨N, _, _, _, _, μN, _, _, nn, ι, mm, χ, p₀, hP, c1, n0, hval, hdec, hR, C, hC, hcov⟩ := parH hσ hJ
  have one : incM F (1 : Matrix (Fin n₁) (Fin n₁) E) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have q2 : ∀ g, (Ψ.symm g).1.val = mat g := fun g => by
    have := q1 (Ψ.symm g)
    rw [Units.val_one, one, Matrix.mul_one, Matrix.one_mul, Ψ.apply_symm_apply] at this
    exact this.symm
  have eA : incM F (fc H.x y' H.ι) = fc (incV F H.x) (incV F y') (incM F H.ι) := by
    ext i j
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun j => rfl) j) j
  have ey : incV F H.y = inclR (F := F) (AF F) (σ ξ) • incV F y' := funext fun i => by
    simp only [incV, hy', Pi.smul_apply, smul_eq_mul, ← map_mul, mul_inv_cancel_left₀ hsξ]
  have cols : ∀ p g (t : (AE F E)ˣ), ∃ (b : AE F E) (r w : Fin n₁ → AE F E), (p = p₀ → b = 0 ∧ r = 0 ∧ w = 0) ∧
      mat (Φ (nn p * ι (Ψ.symm g) * mm t)) *ᵥ incV F H.x = t.1 • incV F H.x ∧
      mat (Φ (nn p * ι (Ψ.symm g) * mm t)) *ᵥ incV F y' = b • incV F H.x + cA σ (t⁻¹).1 • incV F y' + incM F H.ι *ᵥ w ∧
      mat (Φ (nn p * ι (Ψ.symm g) * mm t)) * incM F H.ι = Matrix.vecMulVec (incV F H.x) r + incM F H.ι * mat g := fun p g t => by
    obtain ⟨b, r, w, e1, e2⟩ := hval p (Ψ.symm g) t
    have := p1 (nn p * ι (Ψ.symm g) * mm t)
    rw [e1, q2, hu.unit_spec, eA] at this
    exact ⟨b, r, w, e2, fc_cols this⟩
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, μN, inferInstance, inferInstance, _, _, _, χ,
    hP.transport Φ Ψ, c1, fun u => ⟨fun hu' => ?_, ?_⟩, fun t g => ?_, fun p => ?_, C, hC, fun p => ?_⟩
  · obtain ⟨u1, u2⟩ := mem_unip.1 hu'
    obtain ⟨p, v, e⟩ := hdec (Φ.symm u) 1 (by
      have e1 := congrArg (· *ᵥ Pi.single 0 1) (p1 (Φ.symm u))
      have e2 : incM F hu.unit.1 *ᵥ Pi.single 0 1 = incV F H.x := by
        rw [hu.unit_spec, eA, Matrix.mulVec_single_one]; rfl
      simp only [← Matrix.mulVec_mulVec, Φ.apply_symm_apply] at e1
      rw [e2, u1, ← e2] at e1
      rw [Units.val_one, one_smul]
      exact (Matrix.mulVec_injective_of_isUnit (hu.unit.isUnit.map (inclR (F := F) (AF F)).mapMatrix) e1).symm)
    obtain ⟨b, r, w, -, -, -, e3⟩ := cols p (Ψ v) 1
    rw [Ψ.symm_apply_apply, ← e, Φ.apply_symm_apply] at e3
    have hv : Ψ v = 1 := mat_inj (Matrix.toLin'.injective (LinearMap.ext fun z => by
      obtain ⟨a, ha⟩ := u2 z
      rw [Matrix.mulVec_mulVec, e3, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, ← Matrix.mulVec_mulVec, op_smul_eq_smul] at ha
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, mat_one, Matrix.one_mulVec]
      exact (hfr.ad.indep (t := 0) (t' := 0) (congrArg (· + _) ((add_comm _ _).trans ha))).1))
    refine ⟨p, ?_⟩
    rw [(map_eq_one_iff Ψ Ψ.injective).1 hv, map_one, map_one, mul_one, mul_one] at e
    rw [← e, Φ.apply_symm_apply]
  · rintro ⟨p, rfl⟩
    obtain ⟨b, r, w, -, e1, -, e3⟩ := cols p 1 1
    rw [map_one, map_one, map_one, mul_one, mul_one] at e1 e3
    refine mem_unip.2 ⟨e1.trans (one_smul _ _), fun z => ⟨r ⬝ᵥ z, ?_⟩⟩
    rw [Matrix.mulVec_mulVec, e3, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, mat_one, Matrix.mul_one, op_smul_eq_smul]
    exact add_comm _ _
  · obtain ⟨b, r, w, e0, e1, e2, e3⟩ := cols p₀ g t
    obtain ⟨rfl, rfl, rfl⟩ := e0 rfl
    rw [n0, one_mul, map_mul] at e1 e2 e3
    refine ⟨e1, ?_, e3.trans (add_eq_right.2 (Matrix.ext fun i j => mul_zero (incV F H.x i)))⟩
    rw [ey, Matrix.mulVec_smul, smul_comm]
    exact congrArg _ (e2.trans (by simp))
  · obtain ⟨R, a, b⟩ := hR p
    exact ⟨R, a, fun x => by rw [← map_mul, b]⟩
  · obtain ⟨q, a, p', b, c⟩ := hcov p
    exact ⟨q, p2 _ a, p', b, by rw [← map_mul, c]⟩
end PositivityTheory.ThKCT.Unf
