-- Prove2me | solution 1 for GlobalTheory.OrthoFrame.frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:07.477934+00:00
-- url     : https://prove2.me/submissions/2be4462a-5dde-4766-88d9-216a2944a600

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
import Definitions.hex_bd.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepresentModRingOfIntegers
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftBasisModN
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModN
import Theorems.hex_c0.hex_17.Thm_GlobalTheory_OrthoFrame_represent
import Theorems.hex_93.hex_17.Thm_GlobalTheory_OrthoFrame_freeModN
import Theorems.hex_5f.hex_38.Thm_GlobalTheory_OrthoFrame_orthoFinite
import Theorems.hex_38.hex_10.Thm_GlobalTheory_OrthoFrame_mk_eq_zero_iff
import Theorems.hex_e5.hex_2a.Thm_GlobalTheory_OrthoFrame_modN_add
import Theorems.hex_db.hex_db.Thm_GlobalTheory_OrthoFrame_modN_smul_of
import Theorems.hex_03.hex_7e.Thm_GlobalTheory_OrthoFrame_modN_sum
import Theorems.hex_58.hex_74.Thm_GlobalTheory_OrthoFrame_modN_of_dvd
import Theorems.hex_fc.hex_7f.Thm_GlobalTheory_OrthoFrame_calc_gram
import Theorems.hex_e7.hex_fc.Thm_GlobalTheory_OrthoFrame_calc_inv
import Theorems.hex_60.hex_2d.Thm_GlobalTheory_OrthoFrame_calc_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
import Theorems.hex_f7.hex_91.Thm_GlobalTheory_NormSurjMod_exists_mul_bar_sub_eq_nsmul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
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
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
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
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resL_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resR_lagr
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.OrthoFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.OrthoFrame
theorem _root_.solution (H : Host E) (D : Datum H) (N : ℕ) (hN : 0 < N) (T : 𝓞 E →+ ℤ)
    (hskew : ∀ c, T (H.bar c) = - T c)
    (hperf : ∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T (c * d)) → ∃ b : 𝓞 E, c = N • b) :
    ∃ e : Fin (D.p + D.q) → D.La, (∀ a : D.La, ∃ c : Fin (D.p + D.q) → 𝓞 E, D.ModN N (a - ∑ i, c i • e i)) ∧
      ∀ c d : Fin (D.p + D.q) → 𝓞 E,
        (N : ℤ) ∣ D.EF (∑ i, c i • e i) (∑ i, d i • e i) - ∑ i, T (c i * H.bar (d i)) := by
  classical
  set r := D.p + D.q
  set I := idealN E N
  set π := Ideal.Quotient.mk I
  have hπ : ∀ x, π x = 0 ↔ ∃ b : 𝓞 E, x = N • b := mk_eq_zero_iff N
  haveI : Finite (𝓞 E ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _ (by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hN.ne')
  have hIb : I ≤ I.comap (H.bar : 𝓞 E →+* 𝓞 E) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show (H.bar : 𝓞 E →+* 𝓞 E) (N : 𝓞 E) ∈ I
    rw [map_natCast]; exact Ideal.mem_span_singleton_self _
  set s : (𝓞 E ⧸ I) →+* (𝓞 E ⧸ I) := Ideal.quotientMap I (H.bar : 𝓞 E →+* 𝓞 E) hIb
  have hs : ∀ x, s (π x) = π (H.bar x) := fun x => Ideal.quotientMap_mk
  have hss : ∀ y, s (s y) = y := by
    intro y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hs, hs, GlobalTheory.HostModel.bar_bar]
  have perf : ∀ x : 𝓞 E, (∀ c, (N : ℤ) ∣ T (c * x)) → π x = 0 := by
    intro x hx; rw [hπ]; exact hperf x (fun d => by rw [mul_comm]; exact hx d)
  have hskEF : ∀ x y, D.EF x y = - D.EF y x := by
    intro x y; have := D.alt (x + y)
    simp only [map_add, LinearMap.add_apply, D.alt] at this; linarith
  have hrep := fun (a b : D.La) => represent N hN T hperf
      (AddMonoidHom.mk' (fun c : 𝓞 E => D.EF (c • a) b) (fun c c' => by simp [add_smul]))
  choose h hh using hrep
  have hh' : ∀ a b c, (N : ℤ) ∣ D.EF (c • a) b - T (c * h a b) := fun a b c => by
    have := hh a b c; rwa [AddMonoidHom.mk'_apply] at this
  have Hadd : ∀ a a' b, π (h (a + a') b) = π (h a b) + π (h a' b) := by
    intro a a' b
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    apply perf
    intro c
    have e1 := hh' (a + a') b c; have e2 := hh' a b c; have e3 := hh' a' b c
    have : T (c * (h (a + a') b - (h a b + h a' b))) =
        -((D.EF (c • (a + a')) b - T (c * h (a + a') b)) - (D.EF (c • a) b - T (c * h a b)) -
          (D.EF (c • a') b - T (c * h a' b))) := by
      rw [smul_add, map_add, LinearMap.add_apply, mul_sub, mul_add, map_sub, map_add]; ring
    rw [this]; exact ((e1.sub e2).sub e3).neg_right
  have Hsmul : ∀ (x : 𝓞 E) a b, π (h (x • a) b) = π x * π (h a b) := by
    intro x a b
    rw [← map_mul, ← sub_eq_zero, ← map_sub]
    apply perf; intro c
    have e1 := hh' (x • a) b c; have e2 := hh' a b (c * x)
    have : T (c * (h (x • a) b - x * h a b)) =
        (D.EF (c • x • a) b - T (c * h (x • a) b)) * (-1) + (D.EF ((c * x) • a) b - T (c * x * h a b)) := by
      rw [smul_smul, mul_sub, map_sub, ← mul_assoc]; ring
    rw [this]; exact (dvd_mul_of_dvd_left e1 _).add e2
  have Hherm : ∀ a b, π (h b a) = s (π (h a b)) := by
    intro a b
    rw [hs, ← sub_eq_zero, ← map_sub]
    apply perf; intro c
    have e1 := hh' b a c; have e2 := hh' a b (H.bar c)
    have hEF : D.EF (c • b) a = - D.EF (H.bar c • a) b := by
      rw [hskEF (c • b) a, D.adj (H.bar c) a b, GlobalTheory.HostModel.bar_bar]
    have hT : T (c * H.bar (h a b)) = - T (H.bar c * h a b) := by
      rw [← hskew (H.bar c * h a b)]; congr 1; rw [map_mul, GlobalTheory.HostModel.bar_bar]
    have : T (c * (h b a - H.bar (h a b))) =
        (D.EF (c • b) a - T (c * h b a)) * (-1) + (-(D.EF (H.bar c • a) b - T (H.bar c * h a b))) := by
      rw [mul_sub, map_sub, hT, hEF]; ring
    rw [this]; exact (dvd_mul_of_dvd_left e1 _).add e2.neg_right
  have Hzero : ∀ a b, D.ModN N a → π (h a b) = 0 := by
    rintro a b ⟨a', rfl⟩
    apply perf; intro c
    have e1 := hh' (N • a') b c
    have : T (c * h (N • a') b) = (N : ℤ) * D.EF (c • a') b - (D.EF (c • N • a') b - T (c * h (N • a') b)) := by
      rw [smul_comm, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]; ring
    rw [this]; exact (dvd_mul_right _ _).sub e1
  have Hzero_right : ∀ a b, D.ModN N b → π (h a b) = 0 := by
    intro a b hb; rw [Hherm b a, Hzero b a hb, map_zero]
  have Hadd_right : ∀ a b b', π (h a (b + b')) = π (h a b) + π (h a b') := by
    intro a b b'
    rw [Hherm (b + b') a, Hadd, map_add, ← Hherm b a, ← Hherm b' a]
  have Hsum_left : ∀ (c : Fin r → 𝓞 E) (v : Fin r → D.La) b,
      π (h (∑ i, c i • v i) b) = ∑ i, π (c i) * π (h (v i) b) := by
    intro c v b
    let F : D.La →+ (𝓞 E ⧸ I) := AddMonoidHom.mk' (fun a => π (h a b)) (fun a a' => Hadd a a' b)
    have := map_sum F (fun i => c i • v i) Finset.univ
    simp only [F, AddMonoidHom.mk'_apply] at this
    rw [this]; exact Finset.sum_congr rfl fun i _ => Hsmul _ _ _
  have Hsum_right : ∀ (a : D.La) (d : Fin r → 𝓞 E) (v : Fin r → D.La),
      π (h a (∑ j, d j • v j)) = ∑ j, s (π (d j)) * π (h a (v j)) := by
    intro a d v
    rw [Hherm (∑ j, d j • v j) a, Hsum_left, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Hherm a (v j), hss]
  obtain ⟨e₀, hspan, hind⟩ := freeModN H D N hN
  set G : Matrix (Fin r) (Fin r) (𝓞 E ⧸ I) := Matrix.of fun i j => π (h (e₀ i) (e₀ j)) with hG
  have hGu : IsUnit G := by
    have key : ∀ x : Fin r → (𝓞 E ⧸ I), Matrix.vecMul x G = 0 → x = 0 := by
      intro x hx
      choose xl hxl using fun i => Ideal.Quotient.mk_surjective (I := I) (x i)
      have h1 : ∀ j, π (h (∑ i, xl i • e₀ i) (e₀ j)) = 0 := by
        intro j
        rw [Hsum_left]
        have := congrFun hx j
        simp only [Matrix.vecMul, dotProduct, G, Matrix.of_apply, Pi.zero_apply] at this
        rw [← this]; simp only [π, hxl]
      have h2 : ∀ b, π (h (∑ i, xl i • e₀ i) b) = 0 := by
        intro b
        obtain ⟨c, hc⟩ := hspan b
        have : π (h (∑ i, xl i • e₀ i) b) = π (h (∑ i, xl i • e₀ i) (∑ j, c j • e₀ j)) +
            π (h (∑ i, xl i • e₀ i) (b - ∑ j, c j • e₀ j)) := by
          rw [← Hadd_right, add_sub_cancel]
        rw [this, Hsum_right, Hzero_right _ _ hc]
        simp [h1]
      have h3 : D.ModN N (∑ i, xl i • e₀ i) := modN_of_dvd D N _ (fun b => by
        obtain ⟨z, hz⟩ := (hπ _).1 (h2 b)
        have := hh' (∑ i, xl i • e₀ i) b 1
        rw [one_smul, one_mul, hz, map_nsmul, nsmul_eq_mul] at this
        have := this.add (dvd_mul_right (N : ℤ) (T z))
        simpa using this)
      funext i
      obtain ⟨b, hb⟩ := hind xl h3 i
      rw [← hxl i, hb, Pi.zero_apply, hπ]; exact ⟨b, rfl⟩
    rw [← Matrix.vecMul_surjective_iff_isUnit]
    apply Finite.surjective_of_injective
    intro x y hxy
    have hxy' : Matrix.vecMul x G = Matrix.vecMul y G := hxy
    have := key (x - y) (by rw [Matrix.sub_vecMul, hxy', sub_self])
    exact sub_eq_zero.mp this
  have hτ : ∃ τ, τ + s τ = 1 := ⟨π H.w0, by
    rw [hs, GlobalTheory.HostModel.cmHost_bar_halfIntegerGenerator, ← map_add, add_sub_cancel, map_one]⟩
  have hnorm : ∀ u, IsUnit u → s u = u → ∃ x, s x * x = u := by
    intro u hu hsu
    obtain ⟨ul, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) u
    obtain ⟨w, hw⟩ := hu
    obtain ⟨vl, hvl⟩ := Ideal.Quotient.mk_surjective (I := I) (↑w⁻¹ : 𝓞 E ⧸ I)
    have h1 : ∃ b : 𝓞 E, H.bar ul - ul = N • b := by
      rw [← hπ, map_sub, ← hs]; exact sub_eq_zero.mpr hsu
    have h2 : ∃ v b : 𝓞 E, ul * v - 1 = N • b := ⟨vl, by
      rw [← hπ, map_sub, map_mul, hvl, map_one, ← hw, Units.mul_inv, sub_self]⟩
    obtain ⟨x, b, hx⟩ := GlobalTheory.NormSurjMod.exists_mul_bar_sub_eq_nsmul H N hN ul h1 h2
    refine ⟨π x, ?_⟩
    rw [hs, ← map_mul, ← sub_eq_zero, ← map_sub, mul_comm, hπ]; exact ⟨b, hx⟩
  have hGh : Matrix.transpose (G.transpose.map s) = G.transpose := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply, G, Matrix.of_apply]
    exact (Hherm (e₀ i) (e₀ j)).symm
  obtain ⟨a, ha⟩ := orthoFinite (𝓞 E ⧸ I) s hss hτ hnorm r G.transpose hGh ((Matrix.isUnit_transpose _).2 hGu)
  have ha' : a.1.transpose * G * (a.1.map s) = 1 := by
    have := congrArg Matrix.transpose ha
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.transpose_one, ← Matrix.mul_assoc] at this
  choose A hA using fun i k => Ideal.Quotient.mk_surjective (I := I) (a.1 i k)
  choose B hB using fun k j => Ideal.Quotient.mk_surjective (I := I) ((a⁻¹ : GL (Fin r) (𝓞 E ⧸ I)).1 k j)
  replace hA : ∀ i k, π (A i k) = a.1 i k := hA
  replace hB : ∀ k j, π (B k j) = (a⁻¹ : GL (Fin r) (𝓞 E ⧸ I)).1 k j := hB
  obtain ⟨e, he⟩ : ∃ e : Fin r → D.La, ∀ k, e k = ∑ i, A i k • e₀ i := ⟨_, fun _ => rfl⟩
  have hON : ∀ k l, π (h (e k) (e l)) = (1 : Matrix (Fin r) (Fin r) (𝓞 E ⧸ I)) k l := by
    intro k l
    rw [← ha', he, he, Hsum_left]
    simp only [Hsum_right, hA]
    exact calc_gram s a.1 G k l
  refine ⟨e, ?_, ?_⟩
  · intro b
    obtain ⟨c0, hc0⟩ := hspan b
    refine ⟨fun k => ∑ j, c0 j * B k j, ?_⟩
    have hre : ∑ k, (∑ j, c0 j * B k j) • e k = ∑ i, (∑ k, (∑ j, c0 j * B k j) * A i k) • e₀ i := by
      simp only [he, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    have : b - ∑ k, (∑ j, c0 j * B k j) • e k = (b - ∑ j, c0 j • e₀ j) +
        ∑ i, (c0 i - ∑ k, (∑ j, c0 j * B k j) * A i k) • e₀ i := by
      rw [hre, ← sub_add_sub_cancel b (∑ j, c0 j • e₀ j), ← Finset.sum_sub_distrib]
      simp only [sub_smul]
    rw [this]
    refine modN_add hc0 (modN_sum _ _ fun i _ => modN_smul_of _ _ ?_)
    rw [← hπ]
    simp only [map_sub, map_sum, map_mul, hA, hB]
    exact calc_inv (fun j => π (c0 j)) a.1 (a⁻¹ : GL (Fin r) (𝓞 E ⧸ I)).1 (Units.mul_inv a) i
  · intro c d
    have h1 := hh' (∑ i, c i • e i) (∑ i, d i • e i) 1
    rw [one_smul, one_mul] at h1
    have h2 : π (h (∑ i, c i • e i) (∑ i, d i • e i)) = π (∑ i, c i * H.bar (d i)) := by
      rw [Hsum_left, map_sum]
      simp only [Hsum_right, hON]
      rw [calc_one]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hs]
    obtain ⟨z, hz⟩ := (hπ (h (∑ i, c i • e i) (∑ i, d i • e i) - ∑ i, c i * H.bar (d i))).1 (by rw [map_sub, h2, sub_self])
    have hT' : T (h (∑ i, c i • e i) (∑ i, d i • e i)) = T (N • z) + T (∑ i, c i * H.bar (d i)) := by
      rw [← map_add, ← hz, sub_add_cancel]
    rw [map_sum, map_nsmul, nsmul_eq_mul] at hT'
    rw [hT'] at h1
    have e3 : D.EF (∑ i, c i • e i) (∑ i, d i • e i) - ∑ i, T (c i * H.bar (d i)) =
        D.EF (∑ i, c i • e i) (∑ i, d i • e i) - ((N : ℤ) * T z + ∑ i, T (c i * H.bar (d i))) + (N : ℤ) * T z := by
      ring
    rw [e3]; exact h1.add (dvd_mul_right _ _)
end GlobalTheory.OrthoFrame
