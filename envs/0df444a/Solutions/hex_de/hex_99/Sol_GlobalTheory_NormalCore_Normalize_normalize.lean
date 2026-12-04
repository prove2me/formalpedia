-- Prove2me | solution 1 for GlobalTheory.NormalCore.Normalize.normalize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T19:06:44.964039+00:00
-- url     : https://prove2.me/submissions/b2c6158a-c6b1-4327-b6f2-57efa34bd719

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExists
import Theorems.hex_83.hex_8e.Thm_GlobalTheory_NormalCore_Normalize_bdd_mul
import Theorems.hex_22.hex_b1.Thm_GlobalTheory_NormalCore_Normalize_bdd_add
import Theorems.hex_9a.hex_59.Thm_GlobalTheory_NormalCore_Normalize_bdd_sub
import Theorems.hex_10.hex_66.Thm_GlobalTheory_NormalCore_Normalize_bdd_mono
import Theorems.hex_cd.hex_4e.Thm_GlobalTheory_NormalCore_Normalize_bdd_one
import Theorems.hex_8e.hex_ad.Thm_GlobalTheory_NormalCore_Normalize_bdd_vecMulVec
import Theorems.hex_4c.hex_9c.Thm_GlobalTheory_NormalCore_Normalize_bdd_transpose
import Theorems.hex_ec.hex_79.Thm_GlobalTheory_NormalCore_Normalize_val_single_le_one
import Theorems.hex_40.hex_1b.Thm_GlobalTheory_NormalCore_Normalize_exists_inv_of_bdd_sub_one
import Theorems.hex_bc.hex_a1.Thm_GlobalTheory_NormalCore_Normalize_bdd_smul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_ca.hex_4d.Thm_GlobalTheory_OddRank_row
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resL_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resR_lagr
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KFinVec.mem_kFinSub
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.Normalize
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.NormalCore.Normalize
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n d : ℕ) (i₀ : Fin n) (j₀ : Fin d) (ϖ : kˣ) (hϖ : IsUnif ϖ) (p₁ p₂ : Matrix (Fin n) (Fin d) k)
    (hp₁ : ∀ i j, valuation k (p₁ i j) ≤ 1) (hr : ∀ j, p₁ i₀ j = if j = j₀ then 1 else 0)
    (hc : ∀ i, i ≠ i₀ → p₁ i j₀ = 0) (hp₂ : ∀ i, p₂ i j₀ = 0)
    (hS : ∃ S : Matrix (Fin d) (Fin n) k, (∀ j i, valuation k (S j i) ≤ 1) ∧ (∀ i, S j₀ i = 0) ∧ p₂ * S = 1) :
    ∀ Z₁ ∈ box ϖ p₁ (fun _ => 1), ∀ Z₂ ∈ box ϖ p₂ (fun _ => 1), ∃ (g : GL (Fin n) k) (h : GL (Fin d) k),
      (∀ i j, valuation k (g.1 i j) ≤ 1) ∧ (∀ i j, valuation k ((g⁻¹).1 i j) ≤ 1) ∧
      (∀ i j, valuation k (h.1 i j) ≤ 1) ∧ (∀ i j, valuation k ((h⁻¹).1 i j) ≤ 1) ∧
      (∀ i j, valuation k (((g.1)ᵀ * Z₁ * h.1) i j) ≤ 1) ∧
      (∀ j, ((g.1)ᵀ * Z₁ * h.1) i₀ j = if j = j₀ then 1 else 0) ∧
      (∀ i, i ≠ i₀ → ((g.1)ᵀ * Z₁ * h.1) i j₀ = 0) ∧ (∀ i, (Z₂ * h.1) i j₀ = 0) ∧
      ∃ S' : Matrix (Fin d) (Fin n) k, (∀ j i, valuation k (S' j i) ≤ 1) ∧ (∀ i, S' j₀ i = 0) ∧
        Z₂ * h.1 * S' = 1 := by
  intro Z₁ hZ₁ Z₂ hZ₂
  obtain ⟨S, hSi, hS0, hpS⟩ := hS
  have hlt : valuation k (ϖ : k) < 1 := hϖ ▸ uniformizer_lt_one
  have hZ₁' : Bdd (valuation k (ϖ : k)) (Z₁ - p₁) := fun i j => by simpa using hZ₁ i j
  have hZ₂' : Bdd (valuation k (ϖ : k)) (Z₂ - p₂) := fun i j => by simpa using hZ₂ i j
  have hZ₁i : Bdd 1 Z₁ := by
    have := bdd_add (bdd_mono hZ₁' hlt.le) hp₁; rwa [sub_add_cancel] at this

  obtain ⟨e, he⟩ : ∃ e : Fin d → k, e = Pi.single j₀ 1 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : Fin d → k, ε = fun b => Z₁ i₀ b - p₁ i₀ b := ⟨_, rfl⟩
  have hεb : ∀ b, valuation k (ε b) ≤ valuation k (ϖ : k) := fun b => by rw [hε]; exact hZ₁' i₀ b
  have hz : Z₁ i₀ = e + ε := by
    funext b; rw [he, hε]; simp only [Pi.add_apply, hr, Pi.single_apply]; ring
  have hej : ∀ b, valuation k (e b) ≤ 1 := fun b => he ▸ val_single_le_one j₀ b
  obtain ⟨u, hu⟩ : ∃ u, u = Z₁ i₀ j₀ := ⟨_, rfl⟩
  have hεj : ε j₀ = u - 1 := by rw [hε, hu]; simp [hr]
  have hv : valuation k u = 1 := by
    rw [← map_one (valuation k)]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [map_one, ← hεj]; exact (hεb j₀).trans_lt hlt
  have hu0 : u ≠ 0 := fun h => by simp [h] at hv
  have hvi : valuation k u⁻¹ = 1 := by rw [map_inv₀, hv, inv_one]

  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin d) (Fin d) k, X = vecMulVec e ε := ⟨_, rfl⟩
  have hXX : X * X = (u - 1) • X := by
    rw [hX, vecMulVec_mul_vecMulVec, he, dotProduct_single, mul_one, ← he, hεj]
    ext a b; simp [vecMulVec_apply]; ring
  have hXb : Bdd 1 X := by
    have := bdd_vecMulVec hej (fun b => (hεb b).trans hlt.le); rw [mul_one] at this; rwa [hX]
  have h1m : (1 - u⁻¹ • X) * (1 + X) = 1 := by
    have e1 : (1 : k) - u⁻¹ - u⁻¹ * (u - 1) = 0 := by field_simp; ring
    have key : (1 - u⁻¹ • X) * (1 + X) = 1 + ((1 : k) - u⁻¹ - u⁻¹ * (u - 1)) • X := by
      simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, hXX, smul_smul]; module
    rw [key, e1, zero_smul, add_zero]
  have hzH1 : Z₁ i₀ ᵥ* (1 - u⁻¹ • X) = e := by
    rw [vecMul_sub, vecMul_one, vecMul_smul, hX, vecMul_vecMulVec, he, dotProduct_single, mul_one, ← hu,
      smul_smul, inv_mul_cancel₀ hu0, one_smul, hz, ← he]; abel

  obtain ⟨A, hA⟩ : ∃ A, A = Z₂ * (1 - u⁻¹ • X) := ⟨_, rfl⟩
  have hAZ : A - Z₂ = -(u⁻¹ • vecMulVec (Z₂ *ᵥ e) ε) := by
    rw [hA, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hX, mul_vecMulVec]; abel
  have hZ₂c : ∀ i, valuation k (Z₂ i j₀) ≤ valuation k (ϖ : k) := fun i => by
    simpa [hp₂] using hZ₂' i j₀
  have hAZb : Bdd (valuation k (ϖ : k)) (A - Z₂) := fun i b => by
    rw [hAZ, Matrix.neg_apply, Valuation.map_neg, Matrix.smul_apply, smul_eq_mul, map_mul, hvi, one_mul, vecMulVec_apply,
      map_mul, he, mulVec_single_one, col_apply]
    exact (mul_le_mul' (hZ₂c i) ((hεb b).trans hlt.le)).trans_eq (mul_one _)
  have hAp : Bdd (valuation k (ϖ : k)) (A - p₂) := by
    have := bdd_add hAZb hZ₂'; rwa [sub_add_sub_cancel] at this
  have hAc : ∀ i, valuation k (A i j₀) ≤ valuation k (ϖ : k) := fun i => by
    simpa [hp₂] using hAp i j₀

  have hM : Bdd (valuation k (ϖ : k)) (A * S - 1) := by
    have := bdd_mul hAp (c' := 1) hSi; rw [mul_one, Matrix.sub_mul, hpS] at this; exact this
  obtain ⟨N, hNb, hMN⟩ := exists_inv_of_bdd_sub_one hϖ _ hM
  obtain ⟨S', hS'⟩ : ∃ S', S' = S * N := ⟨_, rfl⟩
  have hS'b : Bdd 1 S' := by have := bdd_mul (c := 1) hSi hNb; rw [mul_one] at this; rwa [hS']
  have hS'0 : ∀ i, S' j₀ i = 0 := fun i => by rw [hS', mul_apply]; simp [hS0]
  have hS'r : S'.row j₀ = 0 := funext hS'0
  have hAS : A * S' = 1 := by rw [hS', ← Matrix.mul_assoc, hMN]

  obtain ⟨s, hs⟩ : ∃ s, s = S' *ᵥ (A *ᵥ e) := ⟨_, rfl⟩
  have hs0 : s j₀ = 0 := by rw [hs]; show ∑ l, S' j₀ l * (A *ᵥ e) l = 0; simp [hS'0]
  have hsb : ∀ j, valuation k (s j) ≤ 1 := fun j => by
    rw [hs]; show valuation k (∑ l, S' j l * (A *ᵥ e) l) ≤ 1
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul, he, mulVec_single_one, col_apply]
    exact (mul_le_mul' (hS'b j l) ((hAc l).trans hlt.le)).trans_eq (one_mul _)
  obtain ⟨Y2, hY2⟩ : ∃ Y2 : Matrix (Fin d) (Fin d) k, Y2 = vecMulVec s e := ⟨_, rfl⟩
  have hes : e ⬝ᵥ s = 0 := by rw [he, single_dotProduct, one_mul, hs0]
  have hYY : Y2 * Y2 = 0 := by
    rw [hY2, vecMulVec_mul_vecMulVec, hes, zero_smul]; ext a b; simp [vecMulVec_apply]
  have h2m : (1 - Y2) * (1 + Y2) = 1 := by simp [sub_mul, mul_add, hYY]
  have hY2b : Bdd 1 Y2 := by
    have := bdd_vecMulVec hsb hej; rw [mul_one] at this; rwa [hY2]
  have hAs : A *ᵥ s = A *ᵥ e := by rw [hs, mulVec_mulVec, hAS, one_mulVec]
  have hAH2 : ∀ i, (A * (1 - Y2 : Matrix (Fin d) (Fin d) k)) i j₀ = 0 := fun i => by
    rw [Matrix.mul_sub, Matrix.mul_one, hY2, mul_vecMulVec, hAs, Matrix.sub_apply, vecMulVec_apply, he,
      mulVec_single_one, col_apply]
    simp
  have hH2S : (1 - Y2) * S' = S' := by
    have h0 : e ᵥ* S' = 0 := by rw [he, single_one_vecMul, hS'r]
    rw [Matrix.sub_mul, Matrix.one_mul, hY2, vecMulVec_mul, h0]
    ext a b; simp [vecMulVec_apply]
  have hzh : Z₁ i₀ ᵥ* ((1 - u⁻¹ • X) * (1 - Y2)) = e := by
    rw [← vecMul_vecMul, hzH1, vecMul_sub, vecMul_one, hY2, vecMul_vecMulVec, hes, zero_smul, sub_zero]

  have hH1b : Bdd 1 (1 - u⁻¹ • X) := bdd_sub bdd_one (bdd_smul hXb hvi.le)
  have hH1ib : Bdd 1 (1 + X) := bdd_add bdd_one hXb
  have hH2b : Bdd 1 (1 - Y2) := bdd_sub bdd_one hY2b
  have hH2ib : Bdd 1 (1 + Y2) := bdd_add bdd_one hY2b
  have hhm : (1 - u⁻¹ • X) * (1 - Y2) * ((1 + Y2) * (1 + X)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Y2), h2m, Matrix.one_mul, h1m]
  let hG : GL (Fin d) k := ⟨(1 - u⁻¹ • X) * (1 - Y2), (1 + Y2) * (1 + X), hhm, mul_eq_one_comm.1 hhm⟩
  have hGb : Bdd 1 hG.1 := by have := bdd_mul hH1b hH2b; rwa [mul_one] at this
  have hGib : Bdd 1 (hG⁻¹).1 := by have := bdd_mul hH2ib hH1ib; rwa [mul_one] at this

  obtain ⟨Y, hY⟩ : ∃ Y, Y = Z₁ * hG.1 := ⟨_, rfl⟩
  have hYb : Bdd 1 Y := by have := bdd_mul hZ₁i hGb; rw [mul_one] at this; rwa [hY]
  have hYr : ∀ j, Y i₀ j = e j := fun j => by rw [← hzh, hY]; rfl
  obtain ⟨c, hc'⟩ : ∃ c : Fin n → k, c = fun i => if i = i₀ then 0 else Y i j₀ := ⟨_, rfl⟩
  have hcb : ∀ i, valuation k (c i) ≤ 1 := fun i => by
    rw [hc']; dsimp only; split_ifs
    · simp
    · exact hYb i j₀
  obtain ⟨ei, hei⟩ : ∃ ei : Fin n → k, ei = Pi.single i₀ 1 := ⟨_, rfl⟩
  have heib : ∀ i, valuation k (ei i) ≤ 1 := fun i => hei ▸ val_single_le_one i₀ i
  obtain ⟨Xg, hXg⟩ : ∃ Xg : Matrix (Fin n) (Fin n) k, Xg = vecMulVec ei c := ⟨_, rfl⟩
  have hce : c ⬝ᵥ ei = 0 := by rw [hei, dotProduct_single, mul_one, hc']; simp
  have hXgg : Xg * Xg = 0 := by
    rw [hXg, vecMulVec_mul_vecMulVec, hce, zero_smul]; ext a b; simp [vecMulVec_apply]
  have hgm : (1 - Xg) * (1 + Xg) = 1 := by simp [sub_mul, mul_add, hXgg]
  have hXgb : Bdd 1 Xg := by
    have := bdd_vecMulVec heib hcb; rw [mul_one] at this; rwa [hXg]
  let gG : GL (Fin n) k := ⟨1 - Xg, 1 + Xg, hgm, mul_eq_one_comm.1 hgm⟩
  have hF : (gG.1)ᵀ * Z₁ * hG.1 = Y - vecMulVec c e := by
    have h0 : ei ᵥ* Y = e := by rw [hei, single_one_vecMul]; funext j; exact hYr j
    show (1 - Xg)ᵀ * Z₁ * hG.1 = _
    rw [Matrix.mul_assoc, ← hY, transpose_sub, transpose_one, hXg, transpose_vecMulVec, Matrix.sub_mul,
      Matrix.one_mul, vecMulVec_mul, h0]
  refine ⟨gG, hG, bdd_sub bdd_one hXgb, bdd_add bdd_one hXgb, hGb, hGib, ?_, ?_, ?_, ?_, S', hS'b, hS'0, ?_⟩
  · have := bdd_mul (bdd_mul (bdd_transpose (bdd_sub bdd_one hXgb)) hZ₁i) hGb
    rw [mul_one, mul_one] at this; exact this
  · intro j
    rw [hF, Matrix.sub_apply, vecMulVec_apply, hYr, hc', he]
    simp [Pi.single_apply]
  · intro i hi
    rw [hF, Matrix.sub_apply, vecMulVec_apply, hc', he]
    simp [hi]
  · intro i
    show ((Z₂ * ((1 - u⁻¹ • X) * (1 - Y2)) : Matrix (Fin n) (Fin d) k)) i j₀ = 0
    rw [← Matrix.mul_assoc, ← hA]; exact hAH2 i
  · show Z₂ * ((1 - u⁻¹ • X) * (1 - Y2)) * S' = 1
    rw [← Matrix.mul_assoc, ← hA, Matrix.mul_assoc, hH2S, hAS]
end GlobalTheory.NormalCore.Normalize
