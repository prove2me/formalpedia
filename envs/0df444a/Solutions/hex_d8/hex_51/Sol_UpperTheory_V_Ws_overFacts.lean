-- Prove2me | solution 1 for UpperTheory.V.Ws.overFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:47:00.306815+00:00
-- url     : https://prove2.me/submissions/98c9ef4f-f348-416b-a166-6a1651e76f62

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_35.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_OverFacts
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ee.hex_61.Thm_CrisToDeRhamInjective_Bridge_alg_Bcris_injective_aux_algebraMap_injective
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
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
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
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
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_8b.hex_31.Thm_Reformulated_AutPerF_Bst_algebraMap_injective
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws.OvF
section Mat
variable {k : Type} [Field k]
private theorem low_l {n : M4 k} (h : IsLow n) : adj n * n = 1 := by
  have h1 := h.1
  unfold IsGSp at h1
  simpa using h1
private theorem low_r {n : M4 k} (h : IsLow n) : n * adj n = 1 := mul_eq_one_comm.1 (low_l h)
end Mat
section Grp
variable {k Γ : Type} [Field k] [Group Γ]
end Grp
section Gal
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
variable {D : Raw Ω c} {T T' : Tower D} {hT : T.Le T'} {k : Type} [Field k] {a : c.O →+* k}
end Gal
end UpperTheory.V.Ws.OvF
private theorem eq_of_isLow_of_isUp_adj_mul_of_isUnit_det {k : Type} [Field k] {n m B : M4 k} (hn : IsLow n) (hm : IsLow m)
    (hB : IsUnit B.det) (h1 : IsUp (adj n * B)) (h2 : IsUp (adj m * B)) : n = m := by
  have hnr : n * adj n = 1 := UpperTheory.V.Ws.OvF.low_r hn
  have hmr : m * adj m = 1 := UpperTheory.V.Ws.OvF.low_r hm
  have hXu : IsUnit (adj n * B).det := by
    rw [Matrix.det_mul]
    exact IsUnit.mul (Matrix.isUnit_det_of_left_inverse hnr) hB
  have hC : adj m * n = (adj m * B) * (adj n * B)⁻¹ := by
    have e : adj m * B = (adj m * n) * (adj n * B) := by
      calc adj m * B = adj m * (n * adj n) * B := by rw [hnr, Matrix.mul_one]
        _ = (adj m * n) * (adj n * B) := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hXu, Matrix.mul_one]
  have hCup : IsUp (adj m * n) := by
    rw [hC]
    have a1 : Matrix.BlockTriangular (adj m * B) id := fun i j hij => h2 i j hij
    have a2 : Matrix.BlockTriangular (adj n * B) id := fun i j hij => h1 i j hij
    haveI := Matrix.invertibleOfIsUnitDet _ hXu
    have a3 := a1.mul (Matrix.blockTriangular_inv_of_blockTriangular a2)
    exact fun i j hij => a3 hij
  have hC1 : adj m * n = 1 := by
    obtain ⟨-, hmd, hmz⟩ := hm
    obtain ⟨-, hnd, hnz⟩ := hn
    have m01 := hmz 0 1 (by decide)
    have m02 := hmz 0 2 (by decide)
    have m03 := hmz 0 3 (by decide)
    have m12 := hmz 1 2 (by decide)
    have m13 := hmz 1 3 (by decide)
    have m23 := hmz 2 3 (by decide)
    have n01 := hnz 0 1 (by decide)
    have n02 := hnz 0 2 (by decide)
    have n03 := hnz 0 3 (by decide)
    have n12 := hnz 1 2 (by decide)
    have n13 := hnz 1 3 (by decide)
    have n23 := hnz 2 3 (by decide)
    have m0 := hmd 0
    have m1 := hmd 1
    have m2 := hmd 2
    have m3 := hmd 3
    have d0 := hnd 0
    have d1 := hnd 1
    have d2 := hnd 2
    have d3 := hnd 3
    ext i j
    rcases lt_trichotomy j i with hij | hij | hij
    · rw [hCup i j hij]
      fin_cases i <;> fin_cases j <;> simp_all
    · subst hij
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, adj, sgn, Fin.rev, m01, m02, m03, m12, m13, m23,
        n01, n02, n03, n12, n13, n23, m0, m1, m2, m3, d0, d1, d2, d3]
    · fin_cases i <;> fin_cases j <;> simp (config := {decide := true}) at hij ⊢ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, adj, sgn, Fin.rev, m01, m02, m03, m12, m13, m23,
          n01, n02, n03, n12, n13, n23, m0, m1, m2, m3, d0, d1, d2, d3]
  calc n = (m * adj m) * n := by rw [hmr, Matrix.one_mul]
    _ = m * (adj m * n) := Matrix.mul_assoc _ _ _
    _ = m := by rw [hC1, Matrix.mul_one]
private theorem inv_mul_mem_dec_of_both_map_place {Ω F : Type} [Field Ω] [Field F] [Algebra F Ω] {A A' : ValuationSubring Ω}
    {g₁ g₂ : G F Ω} (h1 : ∀ x, g₁ x ∈ A' ↔ x ∈ A) (h2 : ∀ x, g₂ x ∈ A' ↔ x ∈ A) :
    g₁⁻¹ * g₂ ∈ Dec (F := F) A := by
  unfold Dec
  letI : MulAction (G F Ω) (ValuationSubring Ω) := ValuationSubring.pointwiseMulAction
  rw [MulAction.mem_stabilizer_iff]
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  simp only [mul_inv_rev, inv_inv, AlgEquiv.smul_def, AlgEquiv.mul_apply]
  rw [← h2, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, h1]
private theorem over_fact_of_isLow_of_flag {Ω F F' : Type} [Field Ω] [Field F] [Field F'] [Algebra F Ω] [Algebra F' Ω]
    {φ : G F' Ω →* G F Ω} {ι ι' k : Type} [Field k] {pl : ι → ValuationSubring Ω}
    {pl' : ι' → ValuationSubring Ω} {P : PD ι (G F Ω) k} {P' : PD ι' (G F' Ω) k} (hO : Over φ pl pl' P P')
    (hlow : ∀ v, IsLow (P.n v)) (hflag : ∀ v, ∀ s ∈ Dec (F := F) (pl v), IsUp (adj (P.n v) * P.r s * P.n v))
    (hv : ∀ v' v₁ v₂ (g₁ g₂ : G F Ω), (∀ x, g₁ x ∈ pl' v' ↔ x ∈ pl v₁) → (∀ x, g₂ x ∈ pl' v' ↔ x ∈ pl v₂) → v₁ = v₂)
    (v' : ι') (v : ι) (g : G F Ω) (hg : ∀ x, g x ∈ pl' v' ↔ x ∈ pl v) :
    IsUp (adj (P'.n v') * P.r g * P.n v) := by
  unfold Over at hO
  obtain ⟨-, hOn⟩ := hO
  obtain ⟨v₂, g₂, hg₂, hup⟩ := hOn v'
  have hvv := hv v' v₂ v g₂ g hg₂ hg
  subst hvv
  have hU := hflag v₂ _ (inv_mul_mem_dec_of_both_map_place hg₂ hg)
  have e : adj (P'.n v') * P.r g * P.n v₂ =
      (adj (P'.n v') * P.r g₂ * P.n v₂) * (adj (P.n v₂) * P.r (g₂⁻¹ * g) * P.n v₂) := by
    rw [map_mul]
    calc adj (P'.n v') * P.r g * P.n v₂ = adj (P'.n v') * (P.r g₂ * P.r g₂⁻¹ * P.r g) * P.n v₂ := by
          rw [← map_mul, mul_inv_cancel, map_one, Matrix.one_mul]
      _ = adj (P'.n v') * P.r g₂ * (P.n v₂ * adj (P.n v₂)) * P.r g₂⁻¹ * P.r g * P.n v₂ := by
          rw [UpperTheory.V.Ws.OvF.low_r (hlow v₂)]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e]
  have a1 : Matrix.BlockTriangular (adj (P'.n v') * P.r g₂ * P.n v₂) id := fun i j hij => hup i j hij
  have a2 : Matrix.BlockTriangular (adj (P.n v₂) * P.r (g₂⁻¹ * g) * P.n v₂) id := fun i j hij => hU i j hij
  exact fun i j hij => (a1.mul a2) hij
private theorem over_pd_unique_of_isLow_of_flag {Ω F F' : Type} [Field Ω] [Field F] [Field F'] [Algebra F Ω] [Algebra F' Ω]
    {φ : G F' Ω →* G F Ω} {ι ι' k : Type} [Field k] {pl : ι → ValuationSubring Ω}
    {pl' : ι' → ValuationSubring Ω} {P : PD ι (G F Ω) k} {P' Q' : PD ι' (G F' Ω) k} (hO : Over φ pl pl' P P')
    (hQ : Over φ pl pl' P Q')
    (hlow : ∀ v, IsLow (P.n v)) (hflag : ∀ v, ∀ s ∈ Dec (F := F) (pl v), IsUp (adj (P.n v) * P.r s * P.n v))
    (hv : ∀ v' v₁ v₂ (g₁ g₂ : G F Ω), (∀ x, g₁ x ∈ pl' v' ↔ x ∈ pl v₁) → (∀ x, g₂ x ∈ pl' v' ↔ x ∈ pl v₂) → v₁ = v₂)
    (hl1 : ∀ v', IsLow (P'.n v')) (hl2 : ∀ v', IsLow (Q'.n v')) : P' = Q' := by
  have hQ' := hQ
  unfold Over at hO hQ
  obtain ⟨hOr, hOn⟩ := hO
  obtain ⟨hQr, -⟩ := hQ
  have hr : P'.r = Q'.r := hOr.trans hQr.symm
  have hn : P'.n = Q'.n := by
    funext v'
    obtain ⟨v, g, hg, hup⟩ := hOn v'
    have hup2 := over_fact_of_isLow_of_flag hQ' hlow hflag hv v' v g hg
    have hB : IsUnit (P.r g * P.n v).det := by
      apply Matrix.isUnit_det_of_right_inverse (B := adj (P.n v) * P.r g⁻¹)
      calc P.r g * P.n v * (adj (P.n v) * P.r g⁻¹) = P.r g * (P.n v * adj (P.n v)) * P.r g⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [UpperTheory.V.Ws.OvF.low_r (hlow v), Matrix.mul_one, ← map_mul, mul_inv_cancel, map_one]
    apply eq_of_isLow_of_isUp_adj_mul_of_isUnit_det (hl1 v') (hl2 v') hB
    · simpa only [Matrix.mul_assoc] using hup
    · simpa only [Matrix.mul_assoc] using hup2
  cases P'
  cases Q'
  simp only at hr hn
  subst hr
  subst hn
  rfl
private theorem over_comp_of_over_of_isLow {Ω F F' F'' : Type} [Field Ω] [Field F] [Field F'] [Field F''] [Algebra F Ω]
    [Algebra F' Ω] [Algebra F'' Ω] {φ : G F' Ω →* G F Ω} {ψ : G F'' Ω →* G F' Ω} (hφ : ∀ g x, φ g x = g x)
    {ι ι' ι'' k : Type} [Field k] {pl : ι → ValuationSubring Ω} {pl' : ι' → ValuationSubring Ω}
    {pl'' : ι'' → ValuationSubring Ω} {P : PD ι (G F Ω) k} {P' : PD ι' (G F' Ω) k} {P'' : PD ι'' (G F'' Ω) k}
    (h1 : Over φ pl pl' P P') (h2 : Over ψ pl' pl'' P' P'') (hl : ∀ v', IsLow (P'.n v')) :
    Over (φ.comp ψ) pl pl'' P P'' := by
  unfold Over at h1 h2 ⊢
  obtain ⟨h1r, h1n⟩ := h1
  obtain ⟨h2r, h2n⟩ := h2
  refine ⟨by rw [h2r, h1r]; rfl, fun v'' => ?_⟩
  obtain ⟨v', g', hg', hu'⟩ := h2n v''
  obtain ⟨v, g, hg, hu⟩ := h1n v'
  refine ⟨v, φ g' * g, fun x => ?_, ?_⟩
  · rw [AlgEquiv.mul_apply, hφ, hg', hg]
  · have e1 : P'.r g' = P.r (φ g') := by rw [h1r]; rfl
    have e : adj (P''.n v'') * P.r (φ g' * g) * P.n v =
        (adj (P''.n v'') * P'.r g' * P'.n v') * (adj (P'.n v') * P.r g * P.n v) := by
      rw [e1, map_mul]
      calc adj (P''.n v'') * (P.r (φ g') * P.r g) * P.n v =
            adj (P''.n v'') * P.r (φ g') * (P'.n v' * adj (P'.n v')) * P.r g * P.n v := by
            rw [UpperTheory.V.Ws.OvF.low_r (hl v')]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e]
    have a1 : Matrix.BlockTriangular (adj (P''.n v'') * P'.r g' * P'.n v') id := fun i j hij => hu' i j hij
    have a2 : Matrix.BlockTriangular (adj (P'.n v') * P.r g * P.n v) id := fun i j hij => hu i j hij
    exact fun i j hij => (a1.mul a2) hij
private theorem first_column_and_entry_two_one_of_isUp_adj_mul {k : Type} [Field k] {n M : M4 k} (hn : IsLow n) (h : IsUp (adj n * M)) :
    (∀ i, n i 0 * M 0 0 = M i 0) ∧ (M 0 1 = 0 → M 2 1 = 0 → M 1 1 ≠ 0 → n 2 1 = 0) := by
  obtain ⟨X, hXd⟩ : ∃ X, X = adj n * M := ⟨_, rfl⟩
  have hM : M = n * X := by rw [hXd, ← Matrix.mul_assoc, UpperTheory.V.Ws.OvF.low_r hn, Matrix.one_mul]
  rw [← hXd] at h
  obtain ⟨-, hd, hz⟩ := hn
  have n01 := hz 0 1 (by decide)
  have n02 := hz 0 2 (by decide)
  have n03 := hz 0 3 (by decide)
  have n12 := hz 1 2 (by decide)
  have n13 := hz 1 3 (by decide)
  have n23 := hz 2 3 (by decide)
  have x10 := h 1 0 (by decide)
  have x20 := h 2 0 (by decide)
  have x30 := h 3 0 (by decide)
  have x21 := h 2 1 (by decide)
  have x31 := h 3 1 (by decide)
  have x32 := h 3 2 (by decide)
  have d0 := hd 0
  subst hM
  constructor
  · intro i
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_four, n01, n02, n03, n12, n13, n23, x10, x20, x30,
      x21, x31, x32, d0]
  · intro h01 h21 h11
    simp [Matrix.mul_apply, Fin.sum_univ_four, n01, n02, n03, n12, n13, n23, x10, x20, x30,
      x21, x31, x32, d0] at h01 h21 h11
    rw [h01] at h21 h11
    simp [hd 1] at h21 h11
    tauto
private theorem entry_pow_mul_sub_eq_and_diag_pow {Γ k : Type} [Group Γ] [Field k] (r : Γ →* M4 k) (i j : Fin 4) (hij : i ≠ j)
    (hc : ∀ x y, r (x * y) i j = r x i j * r y j j + r x i i * r y i j)
    (hdi : ∀ x y, r (x * y) i i = r x i i * r y i i) (hdj : ∀ x y, r (x * y) j j = r x j j * r y j j)
    (x : Γ) (m : ℕ) : r (x ^ m) i j * (r x i i - r x j j) = r x i j * (r x i i ^ m - r x j j ^ m) ∧
      r (x ^ m) i i = r x i i ^ m ∧ r (x ^ m) j j = r x j j ^ m := by
  induction m with
  | zero => simp [Matrix.one_apply, hij]
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pow_succ, hc, hdi, hdj, h2, h3]
    refine ⟨?_, by ring, by ring⟩
    linear_combination (r x j j) * h1
private theorem exists_entry_pow_l_pow_ne_zero {Γ k : Type} [Group Γ] [Field k] (l : ℕ) [Fact l.Prime] [CharP k l]
    (r : Γ →* M4 k) (i j : Fin 4) (hij : i ≠ j)
    (hc : ∀ x y, r (x * y) i j = r x i j * r y j j + r x i i * r y i j)
    (hdi : ∀ x y, r (x * y) i i = r x i i * r y i i) (hdj : ∀ x y, r (x * y) j j = r x j j * r y j j)
    (hd : ∀ x (q : Fin 4), r x q q ≠ 0) (x y : Γ) (hx : r x i j ≠ 0) (hy : r y i i ≠ r y j j) :
    ∃ z, ∀ e : ℕ, r (z ^ (l ^ e)) i j ≠ 0 := by
  have key : ∀ z, r z i j ≠ 0 → r z i i ≠ r z j j → ∀ e : ℕ, r (z ^ (l ^ e)) i j ≠ 0 := by
    intro z hz hz' e h0
    have h1 := (entry_pow_mul_sub_eq_and_diag_pow r i j hij hc hdi hdj z (l ^ e)).1
    rw [h0, zero_mul, ← sub_pow_char_pow] at h1
    exact (mul_ne_zero hz (pow_ne_zero _ (sub_ne_zero.2 hz'))) h1.symm
  by_cases h1 : r x i i = r x j j
  · by_cases h2 : r y i j = 0
    · refine ⟨y * x, key _ ?_ ?_⟩
      · rw [hc, h2, zero_mul, zero_add]
        exact mul_ne_zero (hd y i) hx
      · rw [hdi, hdj, h1]
        intro h
        exact hy (mul_right_cancel₀ (hd x j) h)
    · exact ⟨y, key y h2 hy⟩
  · exact ⟨x, key x hx h1⟩
private theorem residue_mul_inv_eq_one_of_map_eq {O k : Type} [CommRing O] [IsLocalRing O] [Field k] (a : O →+* k) (u v : Oˣ)
    (h : a u = a v) : IsLocalRing.residue O ↑(u * v⁻¹) = 1 := by
  have hm : (u : O) - v ∈ IsLocalRing.maximalIdeal O := by
    by_contra hn
    have hu := (IsLocalRing.notMem_maximalIdeal.1 hn).map a
    rw [map_sub, h, sub_self] at hu
    exact not_isUnit_zero hu
  have e : IsLocalRing.residue O u = IsLocalRing.residue O v := Ideal.Quotient.eq.2 hm
  rw [Units.val_mul, map_mul, e, ← map_mul, Units.mul_inv, map_one]
private theorem charP_of_ringHom_kills_maxIdeal {l : ℕ} [Fact l.Prime] (c : Coef l) {k : Type} [Field k] (a : c.O →+* k)
    (ha : ∀ x ∈ IsLocalRing.maximalIdeal c.O, a x = 0) : CharP k l := by
  haveI := c.dvr
  haveI := c.fin
  have hl : ((l : ℕ) : c.O) ∈ IsLocalRing.maximalIdeal c.O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hinj : Function.Injective (algebraMap ℤ_[l] c.O) := by
      intro x y hxy
      have h2 := congrArg (fun z : c.O => (z : PadicAlgCl l)) hxy
      have h3 : Function.Injective (algebraMap ℤ_[l] (PadicAlgCl l)) := by
        rw [IsScalarTower.algebraMap_eq ℤ_[l] ℚ_[l] (PadicAlgCl l)]
        exact (algebraMap ℚ_[l] (PadicAlgCl l)).injective.comp (FaithfulSMul.algebraMap_injective ℤ_[l] ℚ_[l])
      exact h3 (by simpa using h2)
    haveI : FaithfulSMul ℤ_[l] c.O := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    have h4 : IsUnit (algebraMap ℤ_[l] c.O (l : ℤ_[l])) := by simpa using hu
    exact PadicInt.p_nonunit ((isUnit_map_iff (algebraMap ℤ_[l] c.O) _).mp h4)
  rw [CharP.charP_iff_prime_eq_zero (Fact.out)]
  have := ha _ hl
  simpa using this
private theorem exists_pow_res_surj_of_tower_le {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime]
    {c : Coef l} {D : Raw Ω c} {T T' : Tower D} (hT : T.Le T') :
    ∃ e : ℕ, ∀ z : G T.F Ω, ∃ h : G T'.F Ω, resLe hT.le h = z ^ (l ^ e) := by
  obtain ⟨e, he⟩ := hT.pow
  refine ⟨e, fun z => ?_⟩
  have hz : resQ T.F z ∈ T.F.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact z.commutes ⟨x, hx⟩
  have h2 := he _ hz
  refine ⟨IntermediateField.fixingSubgroupEquiv T'.F ⟨_, h2⟩, ?_⟩
  apply AlgEquiv.ext
  intro x
  show ((resQ T.F z) ^ l ^ e) x = (z ^ l ^ e) x
  rw [← map_pow]
  rfl
private theorem diag_product_eq_of_isGSp_of_entries_zero {k : Type} [Field k] {X : M4 k} {ν : k} (h : IsGSp ν X) (z01 : X 0 1 = 0)
    (z02 : X 0 2 = 0) (z03 : X 0 3 = 0) (z13 : X 1 3 = 0) (z23 : X 2 3 = 0) (z12 : X 1 2 * X 2 1 = 0) :
    X 0 0 * X 3 3 = X 1 1 * X 2 2 := by
  unfold IsGSp at h
  have e0 := congrFun (congrFun h 0) 0
  have e1 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_four, adj, sgn, Fin.rev, z01, z02, z03, z13, z23] at e0 e1
  linear_combination e0 - e1 - z12
private theorem exists_entry_ne_zero_of_triangular_mul {Γ Γ' k : Type} [Group Γ] [Group Γ'] [Field k] (l : ℕ) [Fact l.Prime] [CharP k l]
    (φ : Γ' →* Γ) (r : Γ →* M4 k) (r' : Γ' →* M4 k) (hr : ∀ g, r' g = r (φ g))
    (hlift : ∃ e : ℕ, ∀ z, ∃ h, φ h = z ^ (l ^ e)) (i j : Fin 4) (hij : i ≠ j)
    (hc : ∀ x y, r (x * y) i j = r x i j * r y j j + r x i i * r y i j)
    (hdi : ∀ x y, r (x * y) i i = r x i i * r y i i) (hdj : ∀ x y, r (x * y) j j = r x j j * r y j j)
    (hd : ∀ x (q : Fin 4), r x q q ≠ 0) (x y : Γ) (hx : r x i j ≠ 0) (hy : r y i i ≠ r y j j) :
    ∃ h, r' h i j ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_entry_pow_l_pow_ne_zero l r i j hij hc hdi hdj hd x y hx hy
  obtain ⟨e, he⟩ := hlift
  obtain ⟨h, hh⟩ := he z
  exact ⟨h, by rw [hr, hh]; exact hz e⟩
private theorem mul_inv_mul_mul_inv_eq {Γ : Type} [CommGroup Γ] (a b c : Γ) : a * b⁻¹ * (c * a⁻¹) = c * b⁻¹ := by
  rw [mul_comm c, ← mul_assoc, mul_assoc a, mul_comm b⁻¹ a⁻¹, ← mul_assoc, mul_inv_cancel, one_mul, mul_comm]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
set_option maxHeartbeats 1000000
open UpperTheory.V.Ws.OvF
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ (T T' : Tower D) (hT : T.Le T'), T.Fit → ∀ (k : Type) [Field k] (a : c.O →+* k), (∀ x ∈ maximalIdeal c.O, a x = 0) → ∀ (W W' : Finset ℕ) (s t : PD T.ι (G T.F Ω) k) (s' t' : PD T'.ι (G T'.F Ω) k),
      (T.fr W).IsRes a s → (T.fr W).IsRes a t → (T'.fr W').IsRes a s' → (T'.fr W').IsRes a t' → T.OverT hT s s' → T.OverT hT t t' →
      (s = t → s' = t') ∧ (∀ S, Supp S s.r → Supp S s'.r) ∧ (s.In nP → s'.In nP) ∧ (s.In nP → t.In nP → s.SamePs t → s'.SamePs t') ∧
        (Supp nM s.r → Supp nM t.r → s.SameAl t → s'.SameAl t') ∧ (Supp nP s.r → Ent s.r (-wPs) → Ent s'.r (-wPs)) ∧
        (Supp nM s.r → (Ent s.r (-wAl) → Ent s'.r (-wAl)) ∧ (Ent s.r (-wBe) → Ent s'.r (-wBe))) ∧
        ∀ (s₀ : PD Unit (G ℚ Ω) k) (g0 : G ℚ Ω), (frQ D T.pr g0).IsPair a s₀ → T.OverQ s₀ s → ∀ u, (T'.fr W').IsRes a u → T'.OverQ s₀ u → u = s' := by
  intro Ω _ _ _ l _ c D hD T T' hT hF k _ a ha W W' s t s' t' hs ht hs' ht' hss' htt'
  haveI := charP_of_ringHom_kills_maxIdeal c a ha
  have hvT : ∀ (v' : T'.ι) (v₁ v₂ : T.ι) (g₁ g₂ : G T.F Ω), (∀ x, g₁ x ∈ T'.pl v' ↔ x ∈ T.pl v₁) →
      (∀ x, g₂ x ∈ T'.pl v' ↔ x ∈ T.pl v₂) → v₁ = v₂ := by
    intro v' v₁ v₂ g₁ g₂ h1 h2
    obtain ⟨v, -, hu⟩ := T.cover (T'.pl v') (T'.ovl v')
    exact (hu v₁ ⟨g₁, h1⟩).trans (hu v₂ ⟨g₂, h2⟩).symm
  have hO1 : Over (resLe hT.le) T.pl T'.pl s s' := hss'
  have hO2 : Over (resLe hT.le) T.pl T'.pl t t' := htt'
  unfold Over at hO1 hO2
  have hsr : ∀ g, s'.r g = s.r (resLe hT.le g) := fun g => by rw [hO1.1]; rfl
  have htr : ∀ g, t'.r g = t.r (resLe hT.le g) := fun g => by rw [hO2.1]; rfl
  have hunit : ∀ u : (↥c.O)ˣ, a u ≠ 0 := fun u => (u.isUnit.map a).ne_zero
  have hds := hs.res.diag
  have hdt := ht.res.diag
  have hlift := exists_pow_res_surj_of_tower_le hT
  have hdm : ∀ x y (q : Fin 4), s.r (x * y) q q = s.r x q q * s.r y q q := by
    intro x y q
    rw [hds, hds, hds, map_mul, Units.val_mul, map_mul]
  have hd0 : ∀ x (q : Fin 4), s.r x q q ≠ 0 := fun x q => by rw [hds]; exact hunit _
  have hok := hF.1
  refine ⟨?c1, ?c2, ?c3, ?c4, ?c5, ?c6, ?c7, ?c8⟩
  case c1 =>
    intro hst
    subst hst
    exact over_pd_unique_of_isLow_of_flag hss' htt' hs.pair.low hs.pair.flag hvT hs'.pair.low ht'.pair.low
  case c2 =>
    intro S hS g
    rw [hsr]
    exact hS _
  case c3 =>
    rintro ⟨hS, hN⟩
    refine ⟨fun g => by rw [hsr]; exact hS _, fun v' => ?_⟩
    obtain ⟨v, g, hg, hup⟩ := hO1.2 v'
    have hlow' := hs'.pair.low v'
    have hl := hs.pair.low v
    have h6 := (first_column_and_entry_two_one_of_isUp_adj_mul hlow' (M := s.r g * s.n v) (by simpa only [Matrix.mul_assoc] using hup)).2
    have r01 := hS g 0 1 (by decide) (by decide)
    have r02 := hS g 0 2 (by decide) (by decide)
    have r03 := hS g 0 3 (by decide) (by decide)
    have r13 := hS g 1 3 (by decide) (by decide)
    have r23 := hS g 2 3 (by decide) (by decide)
    have r21 := hS g 2 1 (by decide) (by decide)
    have n21 := hN v 2 1 (by decide) (by decide)
    have n01 := hl.2.2 0 1 (by decide)
    have n11 := hl.2.1 1
    have h21 : s'.n v' 2 1 = 0 := h6
      (by simp [Matrix.mul_apply, Fin.sum_univ_four, r01, r02, r03, n01, n21])
      (by simp [Matrix.mul_apply, Fin.sum_univ_four, r21, r23, n01, n21])
      (by simpa [Matrix.mul_apply, Fin.sum_univ_four, r13, n01, n21, n11] using hd0 g 1)
    unfold SuppM
    intro i j hij hw
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd (by decide) hw
      | exact hlow'.2.2 _ _ (by decide)
      | exact h21
  case c4 =>
    rintro ⟨hS, hN⟩ ⟨hSt, hNt⟩ ⟨hr, hn⟩
    refine ⟨fun g => by rw [hsr, htr]; exact hr _, fun v' => ?_⟩
    obtain ⟨v, g, hg, hup⟩ := hO1.2 v'
    have hup2 := over_fact_of_isLow_of_flag htt' ht.pair.low ht.pair.flag hvT v' v g hg
    have e1 := (first_column_and_entry_two_one_of_isUp_adj_mul (hs'.pair.low v') (M := s.r g * s.n v) (by simpa only [Matrix.mul_assoc] using hup)).1 2
    have e2 := (first_column_and_entry_two_one_of_isUp_adj_mul (ht'.pair.low v') (M := t.r g * t.n v) (by simpa only [Matrix.mul_assoc] using hup2)).1 2
    have n00 := (hs.pair.low v).2.1 0
    have m00 := (ht.pair.low v).2.1 0
    have r01 := hS g 0 1 (by decide) (by decide)
    have r02 := hS g 0 2 (by decide) (by decide)
    have r03 := hS g 0 3 (by decide) (by decide)
    have r21 := hS g 2 1 (by decide) (by decide)
    have r23 := hS g 2 3 (by decide) (by decide)
    have q01 := hSt g 0 1 (by decide) (by decide)
    have q02 := hSt g 0 2 (by decide) (by decide)
    have q03 := hSt g 0 3 (by decide) (by decide)
    have q21 := hSt g 2 1 (by decide) (by decide)
    have q23 := hSt g 2 3 (by decide) (by decide)
    simp only [Matrix.mul_apply, Fin.sum_univ_four, n00, m00, r01, r02, r03, r21, r23, q01, q02, q03, q21, q23,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at e1 e2
    have d00 : t.r g 0 0 = s.r g 0 0 := by rw [hds, hdt]
    have d22 : t.r g 2 2 = s.r g 2 2 := by rw [hds, hdt]
    rw [d00, d22, ← hr g, ← hn v] at e2
    apply mul_right_cancel₀ (hd0 g 0)
    linear_combination e1 - e2
  case c5 =>
    intro hS hSt ⟨hr, hn⟩
    refine ⟨fun g => by rw [hsr, htr]; exact hr _, fun v' => ?_⟩
    obtain ⟨v, g, hg, hup⟩ := hO1.2 v'
    have hup2 := over_fact_of_isLow_of_flag htt' ht.pair.low ht.pair.flag hvT v' v g hg
    have e1 := (first_column_and_entry_two_one_of_isUp_adj_mul (hs'.pair.low v') (M := s.r g * s.n v) (by simpa only [Matrix.mul_assoc] using hup)).1 1
    have e2 := (first_column_and_entry_two_one_of_isUp_adj_mul (ht'.pair.low v') (M := t.r g * t.n v) (by simpa only [Matrix.mul_assoc] using hup2)).1 1
    have n00 := (hs.pair.low v).2.1 0
    have m00 := (ht.pair.low v).2.1 0
    have r01 := hS g 0 1 (by decide) (by decide)
    have r02 := hS g 0 2 (by decide) (by decide)
    have r03 := hS g 0 3 (by decide) (by decide)
    have r12 := hS g 1 2 (by decide) (by decide)
    have r13 := hS g 1 3 (by decide) (by decide)
    have q01 := hSt g 0 1 (by decide) (by decide)
    have q02 := hSt g 0 2 (by decide) (by decide)
    have q03 := hSt g 0 3 (by decide) (by decide)
    have q12 := hSt g 1 2 (by decide) (by decide)
    have q13 := hSt g 1 3 (by decide) (by decide)
    simp only [Matrix.mul_apply, Fin.sum_univ_four, n00, m00, r01, r02, r03, r12, r13, q01, q02, q03, q12, q13,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at e1 e2
    have d00 : t.r g 0 0 = s.r g 0 0 := by rw [hds, hdt]
    have d11 : t.r g 1 1 = s.r g 1 1 := by rw [hds, hdt]
    rw [d00, d11, ← hr g, ← hn v] at e2
    apply mul_right_cancel₀ (hd0 g 0)
    linear_combination e1 - e2
  case c6 =>
    unfold Ent
    rintro hS ⟨g, i, j, hw, hne⟩
    obtain ⟨y, -, hy⟩ := hok.g3 (-wPs) (by decide)
    have hne02 : s.r y 2 2 ≠ s.r y 0 0 := by
      rw [hds, hds]
      intro h
      apply hy
      have e : (T.fr ∅).rt (-wPs) y = (T.fr W).χ 2 y * ((T.fr W).χ 0 y)⁻¹ := by
        simp [Fr.rt, wPs, Tower.fr]
      rw [Tower.rb, e]
      exact residue_mul_inv_eq_one_of_map_eq a _ _ h
    have hrel : s.r y 0 0 * s.r y 3 3 = s.r y 1 1 * s.r y 2 2 :=
      diag_product_eq_of_isGSp_of_entries_zero (hs.pair.mult y) (hS y 0 1 (by decide) (by decide)) (hS y 0 2 (by decide) (by decide))
        (hS y 0 3 (by decide) (by decide)) (hS y 1 3 (by decide) (by decide)) (hS y 2 3 (by decide) (by decide))
        (by rw [hS y 2 1 (by decide) (by decide), mul_zero])
    fin_cases i <;> fin_cases j <;> (try exact absurd hw (by decide))
    · obtain ⟨h, hh⟩ := exists_entry_ne_zero_of_triangular_mul l (resLe hT.le) s.r s'.r hsr hlift 2 0 (by decide)
        (fun x z => by
          rw [map_mul]
          simp [Matrix.mul_apply, Fin.sum_univ_four, hS x 2 1 (by decide) (by decide),
            hS x 2 3 (by decide) (by decide)])
        (fun x z => hdm x z 2) (fun x z => hdm x z 0) hd0 g y hne hne02
      exact ⟨h, 2, 0, by decide, hh⟩
    · have hne13 : s.r y 3 3 ≠ s.r y 1 1 := by
        intro h
        apply hne02
        rw [h] at hrel
        apply mul_left_cancel₀ (hd0 y 1)
        linear_combination -hrel
      obtain ⟨h, hh⟩ := exists_entry_ne_zero_of_triangular_mul l (resLe hT.le) s.r s'.r hsr hlift 3 1 (by decide)
        (fun x z => by
          rw [map_mul]
          simp [Matrix.mul_apply, Fin.sum_univ_four, hS z 0 1 (by decide) (by decide),
            hS z 2 1 (by decide) (by decide)])
        (fun x z => hdm x z 3) (fun x z => hdm x z 1) hd0 g y hne hne13
      exact ⟨h, 3, 1, by decide, hh⟩
  case c7 =>
    unfold Ent
    intro hS
    obtain ⟨y, -, hy⟩ := hok.g3 (-wAl) (by decide)
    obtain ⟨y2, -, hy2⟩ := hok.g3 (-wBe) (by decide)
    have hne10 : s.r y 1 1 ≠ s.r y 0 0 := by
      rw [hds, hds]
      intro h
      apply hy
      have e : (T.fr ∅).rt (-wAl) y = (T.fr W).χ 1 y * ((T.fr W).χ 0 y)⁻¹ := by
        simp [Fr.rt, wAl, Tower.fr]
      rw [Tower.rb, e]
      exact residue_mul_inv_eq_one_of_map_eq a _ _ h
    have hne21 : s.r y2 2 2 ≠ s.r y2 1 1 := by
      rw [hds, hds]
      intro h
      apply hy2
      have e : (T.fr ∅).rt (-wBe) y2 = (T.fr W).χ 2 y2 * ((T.fr W).χ 1 y2)⁻¹ := by
        simp [Fr.rt, wBe, Tower.fr]
        exact mul_inv_mul_mul_inv_eq _ _ _
      rw [Tower.rb, e]
      exact residue_mul_inv_eq_one_of_map_eq a _ _ h
    have hrel : s.r y 0 0 * s.r y 3 3 = s.r y 1 1 * s.r y 2 2 :=
      diag_product_eq_of_isGSp_of_entries_zero (hs.pair.mult y) (hS y 0 1 (by decide) (by decide)) (hS y 0 2 (by decide) (by decide))
        (hS y 0 3 (by decide) (by decide)) (hS y 1 3 (by decide) (by decide)) (hS y 2 3 (by decide) (by decide))
        (by rw [hS y 1 2 (by decide) (by decide), zero_mul])
    constructor
    · rintro ⟨g, i, j, hw, hne⟩
      fin_cases i <;> fin_cases j <;> (try exact absurd hw (by decide))
      · obtain ⟨h, hh⟩ := exists_entry_ne_zero_of_triangular_mul l (resLe hT.le) s.r s'.r hsr hlift 1 0 (by decide)
          (fun x z => by
            rw [map_mul]
            simp [Matrix.mul_apply, Fin.sum_univ_four, hS x 1 2 (by decide) (by decide),
              hS x 1 3 (by decide) (by decide)])
          (fun x z => hdm x z 1) (fun x z => hdm x z 0) hd0 g y hne hne10
        exact ⟨h, 1, 0, by decide, hh⟩
      · have hne32 : s.r y 3 3 ≠ s.r y 2 2 := by
          intro h
          apply hne10
          rw [h] at hrel
          apply mul_right_cancel₀ (hd0 y 2)
          linear_combination -hrel
        obtain ⟨h, hh⟩ := exists_entry_ne_zero_of_triangular_mul l (resLe hT.le) s.r s'.r hsr hlift 3 2 (by decide)
          (fun x z => by
            rw [map_mul]
            simp [Matrix.mul_apply, Fin.sum_univ_four, hS z 0 2 (by decide) (by decide),
              hS z 1 2 (by decide) (by decide)])
          (fun x z => hdm x z 3) (fun x z => hdm x z 2) hd0 g y hne hne32
        exact ⟨h, 3, 2, by decide, hh⟩
    · rintro ⟨g, i, j, hw, hne⟩
      fin_cases i <;> fin_cases j <;> (try exact absurd hw (by decide))
      obtain ⟨h, hh⟩ := exists_entry_ne_zero_of_triangular_mul l (resLe hT.le) s.r s'.r hsr hlift 2 1 (by decide)
        (fun x z => by
          rw [map_mul]
          simp [Matrix.mul_apply, Fin.sum_univ_four, hS z 0 1 (by decide) (by decide),
            hS x 2 3 (by decide) (by decide)])
        (fun x z => hdm x z 2) (fun x z => hdm x z 1) hd0 g y2 hne hne21
      exact ⟨h, 2, 1, by decide, hh⟩
  case c8 =>
    intro s₀ g0 hs0 hs0s u hu hus0
    have hc : Over ((resQ T.F).comp (resLe hT.le)) (fun _ => D.pl l) T'.pl s₀ s' :=
      over_comp_of_over_of_isLow (fun _ _ => rfl) hs0s hss' hs.pair.low
    have e : (resQ T.F).comp (resLe hT.le) = resQ T'.F := by
      ext g x
      rfl
    rw [e] at hc
    exact over_pd_unique_of_isLow_of_flag hus0 hc hs0.low hs0.flag (fun _ _ _ _ _ _ _ => Subsingleton.elim _ _) hu.pair.low hs'.pair.low
end UpperTheory.V.Ws
