-- Prove2me | solution 1 for UpperTheory.V.Pa.Lev.multiTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:15:25.283296+00:00
-- url     : https://prove2.me/submissions/2fb5d601-89a4-4faa-ab7a-41146728babd

import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_b6.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_MultiPhi
import Definitions.hex_82.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_MultiPsi
import Definitions.hex_3e.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDualEx
import Definitions.hex_9f.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_MultiTwo
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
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
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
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
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_b7.hex_17.Thm_UpperTheory_V_AlgebraTools_MSplitAlg_prod_root
import Theorems.hex_07.hex_21.Thm_UpperTheory_V_AlgebraTools_SplitAlg_prod_root
import Theorems.hex_70.hex_5d.Thm_UpperTheory_V_AlgebraTools_hkDdProps
import Theorems.hex_68.hex_61.Thm_UpperTheory_V_AlgebraTools_hkDualEx
import Theorems.hex_a7.hex_9b.Thm_UpperTheory_V_AlgebraTools_hkDualExp
import Theorems.hex_83.hex_06.Thm_UpperTheory_V_Pa_Lev_multiPhi
import Theorems.hex_7b.hex_fa.Thm_UpperTheory_V_Pa_Lev_multiPsi
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_ab.hex_29.Thm_UpperTheory_V_W_UniversalOrdinaryDeterminantRing_P3core_p2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.lie_apply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
private theorem sum_ofFn_prod {A ι : Type} [Semiring A] [Fintype ι] (q : ℕ) (T : Fin q → ι → A) :
    ∑ i : Fin q → ι, (List.ofFn fun j => T j (i j)).prod = (List.ofFn fun j => ∑ k, T j k).prod := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.ofFn_succ, List.prod_cons, ← ih (fun j => T j.succ), Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Fin.consEquiv fun _ => ι) _ _ ?_).symm
    intro p
    simp [List.ofFn_succ, Fin.consEquiv]
section
variable {O R V : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup V] [Module R V] {q n : ℕ}
  {Nq : Fin q → ℕ} {act : PU R q n →ₐ[R] Module.End R V} {e : Fin q → Module.End R V} {W : Fin q → Submodule R V}
private theorem emb_C (j : Fin q) (r : O) :
    emb O R j (MvPolynomial.C r : MvPolynomial (Fin n) O) = algebraMap R (PU R q n) (algebraMap O R r) := by
  simp [emb]
private theorem emb_X (j : Fin q) (i : Fin n) :
    emb O R j (MvPolynomial.X i : MvPolynomial (Fin n) O) = (MvPolynomial.X (j, i) : PU R q n) := by
  simp [emb]
private theorem comm_emb (H : HkHyp O Nq act e W) {j j' : Fin q} (h : j ≠ j') (x : MvPolynomial (Fin n) O) :
    Commute (e j) (act (emb O R j' x)) := by
  induction x using MvPolynomial.induction_on with
  | C r => rw [emb_C, AlgHom.commutes]; exact (Algebra.commutes _ _).symm
  | add p p' hp hp' => rw [map_add, map_add]; exact hp.add_right hp'
  | mul_X p i hp => rw [map_mul, map_mul, emb_X]; exact hp.mul_right (H.eX j j' i h)
private theorem mem_emb (H : HkHyp O Nq act e W) {j j' : Fin q} (h : j ≠ j') (x : MvPolynomial (Fin n) O) :
    ∀ v ∈ W j, act (emb O R j' x) v ∈ W j := by
  induction x using MvPolynomial.induction_on with
  | C r => intro v hv; rw [emb_C, AlgHom.commutes]; exact (W j).smul_mem _ hv
  | add p p' hp hp' => intro v hv; rw [map_add, map_add]; exact (W j).add_mem (hp v hv) (hp' v hv)
  | mul_X p i hp => intro v hv; rw [map_mul, map_mul, emb_X]; exact hp _ (H.WX j j' i h v hv)
private theorem comm_list (H : HkHyp O Nq act e W) {j : Fin q} {l : List (Fin q)} (h : j ∉ l)
    (x : MvPolynomial (Fin n) O) : Commute (act (emb O R j x)) (l.map e).prod := by
  apply Commute.list_prod_right
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  have haj : a ≠ j := by
    rintro rfl
    exact h ha
  exact (comm_emb H haj x).symm
private theorem comm_list' (H : HkHyp O Nq act e W) {j : Fin q} {l : List (Fin q)} (h : j ∉ l)
    (x : Fin q → MvPolynomial (Fin n) O) : Commute (e j) (act (l.map fun j => emb O R j (x j)).prod) := by
  rw [map_list_prod]
  apply Commute.list_prod_right
  intro y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
  have hja : j ≠ a := by
    rintro rfl
    exact h ha
  exact comm_emb H hja (x a)
private theorem mem_list (H : HkHyp O Nq act e W) {j : Fin q} {l : List (Fin q)} (h : j ∉ l)
    (x : Fin q → MvPolynomial (Fin n) O) {v : V} (hv : v ∈ W j) :
    act (l.map fun j => emb O R j (x j)).prod v ∈ W j := by
  induction l with
  | nil => simpa using hv
  | cons j' l ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    exact mem_emb H (List.ne_of_not_mem_cons h) _ _ (ih fun h' => h (List.mem_cons_of_mem _ h'))
private theorem tr_list (H : HkHyp O Nq act e W) {l : List (Fin q)} (h : l.Nodup)
    (x : Fin q → MvPolynomial (Fin n) O) {v : V} (hv : ∀ j, v ∈ W j) :
    (l.map e).prod (act (l.map fun j => emb O R j (x j)).prod v) =
      act (l.map fun j => emb O R j (Hk.dd (Hk.NN n (Nq j : O) * x j))).prod v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
    have hc := (comm_list H h.1 (x a)).eq
    have hw := congrArg (fun f : Module.End R V => f ((act (l.map fun j => emb O R j (x j)).prod) v)) hc
    simp only [Module.End.mul_apply] at hw
    rw [← hw, ih h.2]
    exact H.tr a (x a) _ (mem_list H h.1 _ (hv a))
private theorem sum_list (H : HkHyp O Nq act e W) {l : List (Fin q)} (h : l.Nodup)
    (x y : Fin q → MvPolynomial (Fin n) O) :
    act (l.map fun j => emb O R j (x j)).prod * (l.map e).prod * act (l.map fun j => emb O R j (y j)).prod =
      (l.map fun j => act (emb O R j (x j)) * e j * act (emb O R j (y j))).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.prod_cons, map_mul]
    rw [← ih h.2]
    have h1 : Commute (act (l.map fun j => emb O R j (x j)).prod) (e a) := (comm_list' H h.1 x).symm
    have h2 : Commute (act (emb O R a (y a))) (l.map e).prod := comm_list H h.1 (y a)
    have h3 : Commute (act (emb O R a (y a))) (act (l.map fun j => emb O R j (x j)).prod) :=
      (Commute.all _ _).map act
    set A := act (emb O R a (x a))
    set PA := act (l.map fun j => emb O R j (x j)).prod
    set Pe := (l.map e).prod
    set C := act (emb O R a (y a))
    set PC := act (l.map fun j => emb O R j (y j)).prod
    calc A * PA * (e a * Pe) * (C * PC) = A * (PA * e a) * (Pe * C) * PC := by simp only [mul_assoc]
      _ = A * (e a * PA) * (C * Pe) * PC := by rw [h1.eq, h2.eq]
      _ = A * e a * (PA * C) * Pe * PC := by simp only [mul_assoc]
      _ = A * e a * (C * PA) * Pe * PC := by rw [h3.eq]
      _ = A * e a * C * (PA * Pe * PC) := by simp only [mul_assoc]
private theorem prod_list {A : Type} [CommMonoid A] (f : Fin q → A) : ∏ j, f j = ((List.finRange q).map f).prod := by
  rw [← List.ofFn_eq_map, List.prod_ofFn]
private theorem sum_all (H : HkHyp O Nq act e W) {ι : Type} [Fintype ι] {a c : ι → MvPolynomial (Fin n) O}
    (hd : Hk.IsDual a c) :
    ∑ i : Fin q → ι, act (∏ j, emb O R j (a (i j))) * (List.ofFn e).prod * act (∏ j, emb O R j (c (i j))) =
      act (∏ j, emb O R j (Hk.NN n (Nq j : O))) := by
  have hl := List.nodup_finRange q
  have key : ∀ i : Fin q → ι, act (∏ j, emb O R j (a (i j))) * (List.ofFn e).prod * act (∏ j, emb O R j (c (i j)))
      = (List.ofFn fun j => act (emb O R j (a (i j))) * e j * act (emb O R j (c (i j)))).prod := by
    intro i
    rw [prod_list, prod_list, List.ofFn_eq_map, List.ofFn_eq_map]
    exact sum_list H hl (fun j => a (i j)) (fun j => c (i j))
  simp only [key]
  rw [sum_ofFn_prod q (fun j k => act (emb O R j (a k)) * e j * act (emb O R j (c k)))]
  have hs : ∀ j, ∑ k, act (emb O R j (a k)) * e j * act (emb O R j (c k)) = act (emb O R j (Hk.NN n (Nq j : O))) :=
    fun j => H.sum j ι a c hd
  simp only [hs]
  rw [prod_list, map_list_prod, List.ofFn_eq_map, List.map_map]
  rfl
private theorem comm_sym (H : HkHyp O Nq act e W) (j : Fin q) (z : MvPolynomial (Fin n) O) (hz : z.IsSymmetric) :
    Commute (act (emb O R j z)) (List.ofFn e).prod := by
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨j', rfl⟩ := (List.mem_ofFn' _ _).1 hy
  by_cases h : j' = j
  · subst h; exact (H.esym _ z hz).symm
  · exact (comm_emb H h z).symm
end
private theorem esymm_root {O R B : Type} [CommRing O] [CommRing R] [Algebra O R] [CommRing B] {q n : ℕ} (β : R →+* B)
    (P : Fin q → Polynomial B) (j : Fin q) (k : ℕ) (hk : k ≤ n) :
    Ideal.Quotient.mk (mSplitIdeal P n) (MvPolynomial.map β (emb O R j (MvPolynomial.esymm (Fin n) O k)))
      = algebraMap B (MSplitAlg P n) ((-1) ^ k * (P j).coeff (n - k)) := by
  classical
  have hE : ∀ p : MvPolynomial (Fin n) O, MvPolynomial.map β (emb O R j p) =
      MvPolynomial.rename (fun i => (j, i)) (MvPolynomial.map (β.comp (algebraMap O R)) p) := by
    intro p
    simp [emb, MvPolynomial.map_rename, MvPolynomial.map_map]
  rw [hE, MvPolynomial.map_esymm, MvPolynomial.esymm, map_sum, map_sum]
  simp only [map_prod, MvPolynomial.rename_X]
  have hroot := MSplitAlg.prod_root P n j
  have hc' : ((Finset.univ.val.map (MSplitAlg.root P n j)).map fun t => Polynomial.X - Polynomial.C t).prod.coeff (n - k)
      = algebraMap B (MSplitAlg P n) ((P j).coeff (n - k)) := by
    rw [Multiset.map_map, ← Polynomial.coeff_map, ← hroot]
    rfl
  rw [Multiset.prod_X_sub_C_coeff _ (by simp)] at hc'
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, Nat.sub_sub_self hk,
    Finset.esymm_map_val] at hc'
  rw [map_mul, ← hc', map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rfl
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Pa.Lev
theorem _root_.solution :
    ∀ (O R B M V : Type) [CommRing O] [IsDomain O] [CommRing R] [Algebra O R] [CommRing B] [AddCommGroup M] [Module B M] [AddCommGroup V] [Module R V] (q n : ℕ) (Nq : Fin q → ℕ) (β : R →+* B) (P : Fin q → Polynomial B) (act : PU R q n →ₐ[R] Module.End R V) (e : Fin q → Module.End R V) (W : Fin q → Submodule R V) (inc : M →+ V) (tr : V →+ M), HkHyp O Nq act e W → (∀ j, (P j).Monic) → (∀ j, (P j).natDegree = n) → Function.Injective inc → (∀ (t : R) m, inc (β t • m) = t • inc m) → (∀ v, inc (tr v) = (List.ofFn e).prod v) → (∀ j m, inc m ∈ W j) → (∀ j k, k ≤ n → ∀ m, act (emb ℤ R j (MvPolynomial.esymm (Fin n) ℤ k)) (inc m) = inc (((-1) ^ k * (P j).coeff (n - k)) • m)) → TwoMaps (M := M) β P act (∏ j, emb O R j (Hk.NN n (Nq j : O))) := by
  intro O R B M V _ _ _ _ _ _ _ _ _ q n Nq β P act e W inc tr H hmon hdeg hinj hβ htr hW hsym
  classical
  set mkq := Ideal.Quotient.mk (mSplitIdeal P n)
  set f : PU R q n := ∏ j, emb O R j (Hk.NN n (Nq j : O))
  obtain ⟨φ, hφ1, hφ2⟩ := multiPhi R B M V q n β P act inc hmon hdeg hβ hsym
  obtain ⟨ι, hι, a, c, hd⟩ := hkDualEx O n
  have hembZ : ∀ (j : Fin q) (k : ℕ), emb O R j (MvPolynomial.esymm (Fin n) O k) = emb ℤ R j (MvPolynomial.esymm (Fin n) ℤ k) := by
    intro j k
    simp only [emb, RingHom.comp_apply, MvPolynomial.map_esymm]
  have htrS : ∀ (t : R) (v : V), tr (t • v) = β t • tr v := by
    intro t v
    apply hinj
    rw [hβ, htr, htr, map_smul]
  have htrE : ∀ (j : Fin q), ∀ k ≤ n, ∀ v : V,
      tr (act (emb O R j (MvPolynomial.esymm (Fin n) O k)) v) = ((-1) ^ k * (P j).coeff (n - k)) • tr v := by
    intro j k hk v
    apply hinj
    have hc := (comm_sym H j _ (MvPolynomial.esymm_isSymmetric (Fin n) O k)).eq
    have := congrArg (fun g : Module.End R V => g v) hc
    simp only [Module.End.mul_apply] at this
    rw [htr, ← this, ← htr, hembZ, hsym j k hk]
  let ψ : V →+ MSplitAlg P n ⊗[B] M := AddMonoidHom.mk' (fun v => ∑ i : Fin q → ι,
      mkq (MvPolynomial.map β (∏ j, emb O R j (a (i j)))) ⊗ₜ[B] tr (act (∏ j, emb O R j (c (i j))) v))
    (by intro v w; simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib])
  have hψv : ∀ v, ψ v = ∑ i : Fin q → ι,
      mkq (MvPolynomial.map β (∏ j, emb O R j (a (i j)))) ⊗ₜ[B] tr (act (∏ j, emb O R j (c (i j))) v) := fun v => rfl
  have hψ := multiPsi O R B M V q n β P act tr ι a c hd hmon hdeg htrS htrE ψ hψv
  have e1 : ∀ (s : MSplitAlg P n) (x : M), s ⊗ₜ[B] x = s • ((1 : MSplitAlg P n) ⊗ₜ[B] x) := by
    intro s x
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hφψ : ∀ v, φ (ψ v) = act f v := by
    intro v
    rw [hψv, map_sum]
    have hterm : ∀ i : Fin q → ι, φ (mkq (MvPolynomial.map β (∏ j, emb O R j (a (i j)))) ⊗ₜ[B]
        tr (act (∏ j, emb O R j (c (i j))) v)) =
        (act (∏ j, emb O R j (a (i j))) * (List.ofFn e).prod * act (∏ j, emb O R j (c (i j)))) v := by
      intro i
      rw [e1, hφ2, hφ1, htr]
      rfl
    simp only [hterm]
    rw [← LinearMap.sum_apply, sum_all H hd]
  let T : PU R q n → Prop := fun x => ∃ b : B, algebraMap B (MSplitAlg P n) b = mkq (MvPolynomial.map β x) ∧
    ∀ m, act x (inc m) = inc (b • m)
  have hT1 : T 1 := ⟨1, by simp, by simp⟩
  have hTmul : ∀ x y, T x → T y → T (x * y) := by
    rintro x y ⟨b1, h1, k1⟩ ⟨b2, h2, k2⟩
    refine ⟨b1 * b2, by rw [map_mul, map_mul, map_mul, h1, h2], fun m => ?_⟩
    rw [map_mul, Module.End.mul_apply, k2, k1, mul_smul]
  have hTadd : ∀ x y, T x → T y → T (x + y) := by
    rintro x y ⟨b1, h1, k1⟩ ⟨b2, h2, k2⟩
    refine ⟨b1 + b2, by rw [map_add, map_add, map_add, h1, h2], fun m => ?_⟩
    rw [map_add, LinearMap.add_apply, k2, k1, ← map_add, add_smul]
  have hTC : ∀ (j : Fin q) (r : O), T (emb O R j (MvPolynomial.C r)) := by
    intro j r
    refine ⟨β (algebraMap O R r), ?_, fun m => ?_⟩
    · rw [emb_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
      rfl
    · rw [emb_C, AlgHom.commutes, Module.algebraMap_end_apply, hβ]
  have hTes : ∀ (j : Fin q), ∀ k ≤ n, T (emb O R j (MvPolynomial.esymm (Fin n) O k)) := by
    intro j k hk
    refine ⟨(-1) ^ k * (P j).coeff (n - k), (esymm_root β P j k hk).symm, fun m => ?_⟩
    rw [hembZ, hsym j k hk]
  have hTQ : ∀ (j : Fin q) (Q : MvPolynomial (Fin n) O),
      T (emb O R j ((MvPolynomial.esymmAlgHom (Fin n) O n Q : MvPolynomial (Fin n) O))) := by
    intro j Q
    induction Q using MvPolynomial.induction_on with
    | C r =>
      have : ((MvPolynomial.esymmAlgHom (Fin n) O n (MvPolynomial.C r) : MvPolynomial (Fin n) O)) = MvPolynomial.C r := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        rfl
      rw [this]
      exact hTC j r
    | add p p' hp hp' =>
      rw [map_add, Subalgebra.coe_add, map_add]
      exact hTadd _ _ hp hp'
    | mul_X p i hp =>
      rw [map_mul, Subalgebra.coe_mul, map_mul]
      refine hTmul _ _ hp ?_
      have : ((MvPolynomial.esymmAlgHom (Fin n) O n (MvPolynomial.X i) : MvPolynomial (Fin n) O)) =
          MvPolynomial.esymm (Fin n) O (i + 1) := by
        simp [MvPolynomial.esymmAlgHom]
      rw [this]
      exact hTes j _ i.2
  have hTsym : ∀ (j : Fin q) (z : MvPolynomial (Fin n) O), z.IsSymmetric → T (emb O R j z) := by
    intro j z hz
    obtain ⟨Q, hQ⟩ := MvPolynomial.esymmAlgHom_surjective O (σ := Fin n) (n := n) (by simp) ⟨z, hz⟩
    have : z = (MvPolynomial.esymmAlgHom (Fin n) O n Q : MvPolynomial (Fin n) O) := by rw [hQ]
    rw [this]
    exact hTQ j Q
  have hTprod : ∀ z : Fin q → MvPolynomial (Fin n) O, (∀ j, (z j).IsSymmetric) → T (∏ j, emb O R j (z j)) :=
    fun z hz => Finset.prod_induction _ T hTmul hT1 (fun j _ => hTsym j (z j) (hz j))
  have hpoly : ∑ i : Fin q → ι, (∏ j, emb O R j (Hk.dd (Hk.NN n (Nq j : O) * c (i j)))) * (∏ j, emb O R j (a (i j))) = f := by
    simp only [← Finset.prod_mul_distrib, ← map_mul]
    have hpu := Finset.prod_univ_sum (fun _ : Fin q => (Finset.univ : Finset ι))
      (fun j k => emb O R j (Hk.dd (Hk.NN n (Nq j : O) * c k) * a k))
    rw [Fintype.piFinset_univ] at hpu
    rw [← hpu]
    apply Finset.prod_congr rfl
    intro j _
    rw [← map_sum]
    congr 1
    conv_rhs => rw [← (hkDualExp O n ι a c hd (Hk.NN n (Nq j : O))).1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (Hk.NN n (Nq j : O)) (c k), mul_comm]
  have hψinc : ∀ m : M, ψ (inc m) = mkq (MvPolynomial.map β f) • ((1 : MSplitAlg P n) ⊗ₜ[B] m) := by
    intro m
    have hvW : ∀ j, inc m ∈ W j := fun j => hW j m
    have hb : ∀ i : Fin q → ι, ∃ b : B, algebraMap B (MSplitAlg P n) b =
        mkq (MvPolynomial.map β (∏ j, emb O R j (Hk.dd (Hk.NN n (Nq j : O) * c (i j))))) ∧
        tr (act (∏ j, emb O R j (c (i j))) (inc m)) = b • m := by
      intro i
      obtain ⟨b, hb1, hb2⟩ := hTprod (fun j => Hk.dd (Hk.NN n (Nq j : O) * c (i j)))
        (fun j => (hkDdProps O n).2.2.1 _)
      refine ⟨b, hb1, hinj ?_⟩
      rw [htr, ← hb2, prod_list, prod_list, List.ofFn_eq_map]
      exact tr_list H (List.nodup_finRange q) (fun j => c (i j)) hvW
    choose bb hbb1 hbb2 using hb
    rw [hψv]
    simp only [hbb2, ← TensorProduct.smul_tmul, Algebra.smul_def, hbb1, ← map_mul, ← TensorProduct.sum_tmul,
      ← map_sum]
    rw [hpoly, e1]
  refine ⟨φ, ψ, hφ2, hψ, hφψ, ?_⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | tmul s m =>
    obtain ⟨p, rfl⟩ : ∃ p, mkq p = s := Ideal.Quotient.mk_surjective s
    induction p using MvPolynomial.induction_on' generalizing m with
    | monomial u b =>
      have hs : mkq (MvPolynomial.monomial u b) ⊗ₜ[B] m =
          mkq (MvPolynomial.map β (MvPolynomial.monomial u 1)) • ((1 : MSplitAlg P n) ⊗ₜ[B] (b • m)) := by
        rw [← e1, ← TensorProduct.smul_tmul, MvPolynomial.map_monomial, map_one, Algebra.smul_def]
        congr 1
        rw [show algebraMap B (MSplitAlg P n) b = mkq (MvPolynomial.C b) from rfl, ← map_mul,
          MvPolynomial.C_mul_monomial, mul_one]
      rw [hs, hφ2, hφ1, hψ, hψinc, smul_smul, smul_smul, mul_comm]
    | add p1 p2 h1 h2 =>
      rw [map_add, TensorProduct.add_tmul, map_add, map_add, h1, h2, smul_add]
end UpperTheory.V.Pa.Lev
