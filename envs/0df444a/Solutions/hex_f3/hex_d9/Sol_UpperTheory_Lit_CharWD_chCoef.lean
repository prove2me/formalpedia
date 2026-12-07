-- Prove2me | solution 1 for UpperTheory.Lit.CharWD.chCoef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:16:56.129772+00:00
-- url     : https://prove2.me/submissions/eb22f3e1-76dc-4665-87f2-ecd5d05ca3d7

import Definitions.hex_34.hex_3b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_EmbOrbit
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Definitions.hex_35.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInduced
import Definitions.hex_dd.hex_7c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ConclusionFinite_37c661364ca0e793
import Definitions.hex_c7.hex_a5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ChCoef
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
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
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_51.hex_d8.Thm_GlobalTheory_LocLanglands_eig_lpOfChar
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_60.hex_19.Thm_GlobalTheory_PstExt_isPst_enlarge
import Theorems.hex_eb.hex_83.Thm_GlobalTheory_PstLaws_lpDim_wdAt
import Theorems.hex_9a.hex_6b.Thm_GlobalTheory_PstLine_charPol_wdPst
import Theorems.hex_64.hex_96.Thm_GlobalTheory_Pst_BridgeInd_mem_Kur_iff
import Theorems.hex_66.hex_a4.Thm_GlobalTheory_Pst_BridgeParam_exists_isTwist
import Theorems.hex_73.hex_ca.Thm_GlobalTheory_Pst_BridgeParam_wdPst_enlarge
import Theorems.hex_70.hex_b6.Thm_GlobalTheory_Pst_DpstMap_charPol_wdPst
import Theorems.hex_ca.hex_f3.Thm_GlobalTheory_Pst_DpstMap_wdLin_mk
import Theorems.hex_85.hex_a5.Thm_GlobalTheory_Pst_EnlargeCoeff_coe_dQ
import Theorems.hex_1f.hex_3c.Thm_GlobalTheory_Pst_EnlargeCoeff_dQ_mulD
import Theorems.hex_82.hex_89.Thm_GlobalTheory_Pst_EnlargeCoeff_dQ_weilD
import Theorems.hex_bf.hex_58.Thm_GlobalTheory_Pst_EnlargeCoeff_incV_apply
import Theorems.hex_c1.hex_f8.Thm_GlobalTheory_Pst_EnlargeCoeff_tensQ_smul
import Theorems.hex_15.hex_4b.Thm_GlobalTheory_Pst_LetterDim_finrank_wdSpace
import Theorems.hex_c6.hex_2a.Thm_GlobalTheory_Pst_Test_lpDim_wdAt
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_9f.hex_c3.Thm_GlobalTheory_Pst_wdAt_of_isPstAt
import Theorems.hex_60.hex_e0.Thm_GlobalTheory_Pst_wdMk_add
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Pst_wdMk_mul
import Theorems.hex_13.hex_43.Thm_GlobalTheory_Published_ParamAboveModel_eq_lpOfChar
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_da.hex_be.Thm_GlobalTheory_SignBasis_apply_eq_smul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
import Theorems.hex_c9.hex_1f.Thm_P2M_Formalism_L2_NC_HC_one___541991261b81
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] Formalism.IndefR.NX.coe_sqrtO
attribute [local simp] Formalism.IndefR.NX.mulC_ofAdd
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.CrysExt.incl_tmul
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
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
attribute [local simp] GlobalTheory.GalOfCusp.compNorm_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Pst.DpstMap.wdLin_mk
attribute [local simp] GlobalTheory.Pst.EnlargeCoeff.coe_dQ
attribute [local simp] GlobalTheory.Pst.EnlargeCoeff.incV_apply
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
attribute [local simp] P2M_Formalism_L2_NC_HC_mul___082d14869b16
attribute [local simp] P2M_Formalism_L2_NC_HC_one___541991261b81
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne
open GlobalTheory.Pst GlobalTheory.TripleGal Module TensorProduct Polynomial Formalism.MainNotions.N
open UpperTheory.Lit.CharWD GlobalTheory.Published
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
private theorem letter_lift {L U D M : Type} [Field L] [Field U] [AddCommGroup D] [Module L D] (m : U →+* End L D)
    (F : Type) [Field F] [Algebra L F] (τ : U →+* F) [AddCommGroup M] [Module F M] (g : D →+ M)
    (h1 : ∀ (a : L) x, g (a • x) = algebraMap L F a • g x) (h2 : ∀ c x, g (m c x) = τ c • g x) :
    ∃ Φ : Letter m F τ →ₗ[F] M, ∀ x, Φ (letterMk m F τ x) = g x := by
  letI : Module L M := Module.compHom _ (algebraMap L F)
  haveI : IsScalarTower L F M := ⟨fun a c y => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let g' : D →ₗ[L] M := { g with map_smul' := h1 }
  have e : ∀ (a : F) x, LinearMap.liftBaseChange F g' (a ⊗ₜ x) = a • g x := fun a x =>
    LinearMap.liftBaseChange_tmul _ _ _ _
  refine ⟨(letterKer m F τ).liftQ (LinearMap.liftBaseChange F g') (iSup_le fun c => ?_), fun x =>
    (e 1 x).trans (one_smul _ _)⟩
  rintro _ ⟨y, rfl⟩
  rw [LinearMap.mem_ker]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [LinearMap.sub_apply, LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
      map_smul, e, e, h2, smul_comm, sub_self]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
private theorem line_smul {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (hd : finrank ℂ W = 1)
    (f : End ℂ W) (c : ℂ) (hc : c ∈ f.charpoly.roots) (v : W) : f v = c • v := by
  rw [mem_roots (LinearMap.charpoly_monic _).ne_zero, ← End.hasEigenvalue_iff_isRoot_charpoly] at hc
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  obtain ⟨d, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℂ) u hu.2).mp hd v
  rw [map_smul, hu.apply_eq_smul, smul_comm]
section
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K L₁ L₂ : FinExt l}
  {V₁ V₂ : Type} [AddCommGroup V₁] [Module ↥L₁.1 V₁] [Module ℚ_[l] V₁] [IsScalarTower ℚ_[l] ↥L₁.1 V₁]
  [AddCommGroup V₂] [Module ↥L₂.1 V₂] [Module ℚ_[l] V₂] [IsScalarTower ℚ_[l] ↥L₂.1 V₂]
open EnlargeCoeff in
private theorem dQ_inv {ρ₁ : Representation ↥L₁.1 ↥(GK K) V₁} {ρ₂ : Representation ↥L₂.1 ↥(GK K) V₂}
    {f : V₁ →ₗ[ℚ_[l]] V₂} {f' : V₂ →ₗ[ℚ_[l]] V₁} (hf : ∀ g v, f (ρ₁ g v) = ρ₂ g (f v))
    (hf' : ∀ g v, f' (ρ₂ g v) = ρ₁ g (f' v)) (e : ∀ v, f (f' v) = v) (y : ↥(Dpst P ρ₂)) :
    dQ P hf (dQ P hf' y) = y := by
  apply Subtype.ext
  rw [coe_dQ, coe_dQ]
  induction (y : V₂ ⊗[ℚ_[l]] Bst P) using TensorProduct.induction_on with
  | zero => simp
  | tmul v b => rw [tensQ_tmul, tensQ_tmul, e]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
open EnlargeCoeff in

private theorem dQ_bij {ρ₁ : Representation ↥L₁.1 ↥(GK K) V₁} {ρ₂ : Representation ↥L₂.1 ↥(GK K) V₂}
    (f : V₁ ≃ₗ[ℚ_[l]] V₂) (hf : ∀ g v, f.toLinearMap (ρ₁ g v) = ρ₂ g (f.toLinearMap v)) :
    Function.Bijective (dQ P hf) := by
  have hf' : ∀ g v, f.symm.toLinearMap (ρ₂ g v) = ρ₁ g (f.symm.toLinearMap v) := fun g v =>
    f.injective ((f.apply_symm_apply _).trans ((congrArg (ρ₂ g) (f.apply_symm_apply v).symm).trans (hf g _).symm))
  exact Function.bijective_iff_has_inverse.2
    ⟨dQ P hf', dQ_inv P hf' hf f.symm_apply_apply, dQ_inv P hf hf' f.apply_symm_apply⟩
open EnlargeCoeff in
private theorem isPst_equiv {ρ₁ : Representation ↥L₁.1 ↥(GK K) V₁} {ρ₂ : Representation ↥L₂.1 ↥(GK K) V₂}
    (f : V₁ ≃ₗ[ℚ_[l]] V₂) (hf : ∀ g v, f.toLinearMap (ρ₁ g v) = ρ₂ g (f.toLinearMap v)) (hV : IsPst P ρ₁) :
    IsPst P ρ₂ := by
  let T : DpstUr P ρ₁ →ₗ[↥(MaximalUnramifiedExtension l)] DpstUr P ρ₂ :=
    { toFun := dQ P hf
      map_add' := (dQ P hf).map_add
      map_smul' := dQ_mulD P hf }
  unfold IsPst at hV ⊢
  rw [← (LinearEquiv.ofBijective T (dQ_bij P f hf)).rank_eq, hV, f.rank_eq]
end
section
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (B : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces B)
private theorem exists_semi {K L₁ L₂ : FinExt l}
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module ↥L₁.1 V₁] [Module ℚ_[l] V₁] [IsScalarTower ℚ_[l] ↥L₁.1 V₁]
    [AddCommGroup V₂] [Module ↥L₂.1 V₂] [Module ℚ_[l] V₂] [IsScalarTower ℚ_[l] ↥L₂.1 V₂]
    {ρ₁ : Representation ↥L₁.1 ↥(GK K) V₁} {ρ₂ : Representation ↥L₂.1 ↥(GK K) V₂} (g : GQ l)
    (S : ↥(Dpst P ρ₁) →+ ↥(Dpst P ρ₂))
    (h1 : ∀ a : ↥L₁.1, ∃ a' : ↥L₂.1, (a' : Om l) = g a ∧ ∀ x, S (a • x) = a' • S x)
    (h2 : ∀ c : ↥(MaximalUnramifiedExtension l), ∃ c' : ↥(MaximalUnramifiedExtension l), (c' : Om l) = g c ∧ ∀ x, S (mulD P ρ₁ c x) = mulD P ρ₂ c' (S x)) :
    ∃ Φ : WDSpace P ι ρ₁ → WDSpace P ι ρ₂, (∀ (z : Om l) y, Φ (ι z • y) = ι (g z) • Φ y) ∧
      ∀ x, Φ (wdMk P ι ρ₁ x) = wdMk P ι ρ₂ (S x) := by
  let θ : ℂ →+* ℂ := ι.toRingHom.comp ((g : Om l →+* Om l).comp ι.symm.toRingHom)
  have hθ : ∀ z, θ (ι z) = ι (g z) := fun z => congrArg (fun t => ι (g t)) (ι.symm_apply_apply z)
  letI := algC ι L₁
  obtain ⟨Φ, hΦ⟩ := @letter_lift _ _ _ (WDSpace P ι ρ₂) _ _ _ _ (mulD P ρ₁) ℂ _ _ (urC ι) _ (Module.compHom _ θ)
    ((AddMonoidHom.mk' (wdMk P ι ρ₂) (wdMk_add P ι ρ₂)).comp S)
    (fun a x => by
      obtain ⟨a', e1, e2⟩ := h1 a
      show wdMk P ι ρ₂ (S (a • x)) = θ (ι a) • wdMk P ι ρ₂ (S x)
      rw [e2, wdMk_smul, hθ, e1])
    (fun c x => by
      obtain ⟨c', e1, e2⟩ := h2 c
      show wdMk P ι ρ₂ (S (mulD P ρ₁ c x)) = θ (ι c) • wdMk P ι ρ₂ (S x)
      rw [e2, wdMk_mul, hθ, e1])
  refine ⟨fun y => Φ y, fun z y => ?_, hΦ⟩
  rw [← hθ]
  exact @LinearMap.map_smul _ _ _ _ _ _ _ (Module.compHom _ θ) Φ _ _
open EnlargeCoeff in

private theorem eig_conj {L₁ L₂ : FinExt l}
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module ↥L₁.1 V₁] [Module ℚ_[l] V₁] [IsScalarTower ℚ_[l] ↥L₁.1 V₁]
    [AddCommGroup V₂] [Module ↥L₂.1 V₂] [Module ℚ_[l] V₂] [IsScalarTower ℚ_[l] ↥L₂.1 V₂]
    [FiniteDimensional ↥L₁.1 V₁] [FiniteDimensional ↥L₂.1 V₂]
    {ρ₁ : Representation ↥L₁.1 ↥(GK B.Kw) V₁} {ρ₂ : Representation ↥L₂.1 ↥(GK B.Kw) V₂} (g : GQ l)
    (d₁ : finrank ↥L₁.1 V₁ = 1) (d₂ : finrank ↥L₂.1 V₂ = 1)
    (s : ↥L₁.1 →+* ↥L₂.1) (hs : ∀ a, (s a : Om l) = g a)
    (f : V₁ ≃ₗ[ℚ_[l]] V₂) (hf : ∀ g v, f.toLinearMap (ρ₁ g v) = ρ₂ g (f.toLinearMap v))
    (hfs : ∀ (a : ↥L₁.1) v, f.toLinearMap (a • v) = s a • f.toLinearMap v) (hV₁ : IsPst P ρ₁)
    (σ : Weil h) (z : Om l) (hz : ι z ∈ (wdPst P ι B h hj ρ₁).eig σ) : ι (g z) ∈ (wdPst P ι B h hj ρ₂).eig σ := by
  have hV₂ := isPst_equiv P f hf hV₁
  haveI := hV₁.finite
  haveI := hV₂.finite
  obtain ⟨T, t1, t2, t3, -⟩ := BridgeParam.exists_isTwist P ρ₂ g
  obtain ⟨Φ, hΦ1, hΦ2⟩ := exists_semi P ι g ((T : End ↥L₂.1 ↥(Dpst P ρ₂)).toAddMonoidHom.comp (dQ P hf))
    (fun a => ⟨s a, hs a, fun x => by
      have e : dQ P hf (a • x) = s a • dQ P hf x := Subtype.ext (tensQ_smul P s hfs a x.1)
      exact (congrArg (T : End ↥L₂.1 ↥(Dpst P ρ₂)) e).trans (map_smul _ _ _)⟩)
    (fun c => ⟨⟨g c, (BridgeInd.mem_Kur_iff g _).1 c.2⟩, rfl, fun x =>
      (congrArg (T : End ↥L₂.1 ↥(Dpst P ρ₂)) (dQ_mulD P hf c x)).trans (LinearMap.congr_fun (t1 c _ rfl) _)⟩)
  have e₁ : finrank ℂ (WDSpace P ι ρ₁) = 1 := (LetterDim.finrank_wdSpace l P ι _ L₁ _ _ hV₁).trans d₁
  have e₂ : finrank ℂ (WDSpace P ι ρ₂) = 1 := (LetterDim.finrank_wdSpace l P ι _ L₂ _ _ hV₂).trans d₂
  obtain ⟨y, hy⟩ : ∃ y, wdMk P ι ρ₂ y ≠ 0 := by
    by_contra hc
    have h0 : (⊤ : Submodule ℂ (WDSpace P ι ρ₂)) = ⊥ := by
      rw [← span_wdMk, Submodule.span_eq_bot]
      rintro _ ⟨y, rfl⟩
      exact not_not.1 fun hn => hc ⟨y, hn⟩
    rw [← finrank_top, h0, finrank_bot] at e₂
    exact zero_ne_one e₂
  obtain ⟨y, rfl⟩ := ((End.isUnit_iff _).1 T.isUnit).2 y
  obtain ⟨x, rfl⟩ := (dQ_bij P f hf).2 y
  have hc : Commute (T : End ↥L₂.1 ↥(Dpst P ρ₂)) (weilD B h P ρ₂ σ) :=
    (t2 _).mul_right (Commute.units_zpow_right (u := phiU P ρ₂) t3 _)
  have k1 := line_smul e₁ (wdRho P ι B h hj ρ₁ σ) (ι z)
    (by rw [← DpstMap.charPol_wdPst P ι B h hj ρ₁ hV₁]; exact hz) (wdMk P ι ρ₁ x)
  have k2 := congrArg Φ k1
  rw [hΦ1, wdRho_mk, hΦ2, hΦ2] at k2
  have k3 : wdRho P ι B h hj ρ₂ σ (wdMk P ι ρ₂ ((T : End ↥L₂.1 ↥(Dpst P ρ₂)) (dQ P hf x))) =
      ι (g z) • wdMk P ι ρ₂ ((T : End ↥L₂.1 ↥(Dpst P ρ₂)) (dQ P hf x)) := by
    refine Eq.trans (congrArg (wdMk P ι ρ₂) ?_) k2
    exact ((congrArg (T : End ↥L₂.1 ↥(Dpst P ρ₂)) (dQ_weilD P B h hf σ x)).trans (LinearMap.congr_fun hc.eq _)).symm
  show ι (g z) ∈ ((wdPst P ι B h hj ρ₂).charPol σ).roots
  rw [DpstMap.charPol_wdPst P ι B h hj ρ₂ hV₂, mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← End.hasEigenvalue_iff_isRoot_charpoly]
  exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr k3, hy⟩
private theorem wdAt_eq_of {a : ℕ} (r : ↥(Dec (F := E) A) →* GL (Fin a) (Om l)) (L : FinExt l)
    (r₂ : ↥(Dec (F := E) A) →* GL (Fin a) ↥L.1) (hm : mapRep (algebraMap ↥L.1 (Om l)) r₂ = r)
    (hV : IsPst P (B.repE L r₂)) : IsPstAt P B r ∧ wdAt P ι B h hj r = wdPst P ι B h hj (B.repE L r₂) := by
  have k : L.1 ≤ (supExt L B.LL).1 := le_sup_left
  have hr : IsPstAt P B r := ⟨supExt L B.LL, mapRep (IntermediateField.inclusion k).toRingHom r₂,
    ⟨le_sup_right, by rw [← hm]; ext g i j; rfl⟩, GlobalTheory.PstExt.isPst_enlarge P B k r₂ hV⟩
  obtain ⟨L₁, r₁, m₁, V₁, e₁⟩ := wdAt_of_isPstAt ι B h hj hr
  have k₁ : L₁.1 ≤ (supExt L₁ L).1 := le_sup_left
  have k₂ : L.1 ≤ (supExt L₁ L).1 := le_sup_right
  have e : mapRep (IntermediateField.inclusion k₁).toRingHom r₁ =
      mapRep (IntermediateField.inclusion k₂).toRingHom r₂ := by
    ext g i j
    exact congrArg (fun f : ↥(Dec (F := E) A) →* GL (Fin a) (Om l) => (f g : Matrix (Fin a) (Fin a) (Om l)) i j)
      (m₁.2.trans hm.symm)
  refine ⟨hr, ?_⟩
  rw [e₁, BridgeParam.wdPst_enlarge P ι B h hj k₁ r₁ V₁, BridgeParam.wdPst_enlarge P ι B h hj k₂ r₂ hV, e]
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne
open GlobalTheory.Pst GlobalTheory.TripleGal Module TensorProduct Polynomial Formalism.MainNotions.N
open UpperTheory.Lit.CharWD GlobalTheory.Published
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace UpperTheory.Lit.CharWD
theorem _root_.solution :
    ChCoef := by
  intro F Ω _ _ _ _ _ l _ A w ι h O _ _ _ Bw hj s κ ξ _ ⟨hp, hs, e⟩
  obtain ⟨L, r, hm, hV, e₁⟩ := wdAt_of_isPstAt ι Bw h hj hp
  let t : ↥L.1 ≃ₐ[ℚ_[l]] ↥(mapExt s L).1 := L.1.equivMap (s : Om l →ₐ[ℚ_[l]] Om l)
  let f : (Fin 1 → ↥L.1) ≃ₗ[ℚ_[l]] (Fin 1 → ↥(mapExt s L).1) := LinearEquiv.piCongrRight fun _ => t.toLinearEquiv
  let r₂ := mapRep (t : ↥L.1 →+* ↥(mapExt s L).1) r
  have hf : ∀ g v, f.toLinearMap (Bw.repE L r g v) = Bw.repE (mapExt s L) r₂ g (f.toLinearMap v) := fun g v =>
    funext fun i => RingHom.map_mulVec (t : ↥L.1 →+* ↥(mapExt s L).1)
      (r (Bw.e.symm g) : Matrix (Fin 1) (Fin 1) ↥L.1) v i
  have hm₂ : mapRep (algebraMap ↥(mapExt s L).1 (Om l)) r₂ = rk1 ((Units.map (s : Qbar l →* Qbar l)).comp κ) := by
    ext g i j
    have := congrArg (fun f : ↥(Dec (F := F) A) →* GL (Fin 1) (Om l) => s ((f g : Matrix (Fin 1) (Fin 1) (Om l)) i j))
      hm.2
    refine Eq.trans this ?_
    fin_cases i; fin_cases j
    simp [rk1]
  obtain ⟨hp₂, e₂⟩ := wdAt_eq_of _ ι Bw h hj _ _ r₂ hm₂ (isPst_equiv _ f hf hV)
  refine ⟨hp₂, hs.of_le fun σ hσ => ?_,
    ParamAboveModel.eq_lpOfChar h _ (GlobalTheory.Pst.Test.lpDim_wdAt _ ι Bw h hj _) _ _ fun σ => ?_⟩
  · have h1 : ξ σ = 1 := Units.ext (ι.injective ((congrArg Units.val hσ).trans (map_one ι).symm))
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h1, map_one, map_one]
  · rw [e₂]
    refine eig_conj _ ι Bw h hj s (by simp) (by simp) (t : ↥L.1 →+* ↥(mapExt s L).1) (fun _ => rfl) f hf
      (fun a v => funext fun i => map_mul t a (v i)) hV σ (ξ σ) ?_
    rw [← e₁, e, GlobalTheory.LocLanglands.eig_lpOfChar]
    exact Multiset.mem_singleton.2 rfl
end UpperTheory.Lit.CharWD
