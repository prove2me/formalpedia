-- Prove2me | solution 1 for UpperTheory.V.Pr.matIrr_open_gd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:17:52.416556+00:00
-- url     : https://prove2.me/submissions/3ee942d4-d241-4de8-a2be-cf6ab55236ff

import Definitions.hex_3e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RatTorsionFree
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_15.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SingleMemSubmodule
import Definitions.hex_ef.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_MatIrrOpenGd
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ee.hex_61.Thm_CrisToDeRhamInjective_Bridge_alg_Bcris_injective_aux_algebraMap_injective
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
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
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_4a.hex_2f.Thm_GlobalTheory_CycInertia_cycZ_Ine_surjective
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_3a.hex_8c.Thm_GlobalTheory_CycInertial_core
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
import Theorems.hex_04.hex_7b.Thm_GlobalTheory_FockCompare_Chart_exists_line
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_8e.hex_fe.Thm_GlobalTheory_HeckeGal_IsLAdicOf_pow_eq_one
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_MemLoc_IsTiltOf_pow_eq_one
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_d1.hex_24.Thm_GlobalTheory_Published_PoitouTate_NineTermExact_sum_eq_zero
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem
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
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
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
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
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
import Theorems.hex_66.hex_08.Thm_UpperTheory_Reformulated_B_SingleMemSubmodule_single_mem
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e3.hex_99.Thm_UpperTheory_V_Aut_LiftRingStatement_core
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_c9.hex_fb.Thm_UpperTheory_V_U3_dat_facts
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
section SlopeTestRemainingChoices
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.UnitaryThreeInertia
section Abstract
variable {K G : Type} [Field K] [Group G]
private theorem f3 : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ ∀ k, k = i ∨ k = i + 1 ∨ k = i + 2 := by decide
private theorem single_mem (d : Fin 3 → K) (hd : Function.Injective d) (W : Submodule K (Fin 3 → K))
    (hW : ∀ v ∈ W, diagonal d *ᵥ v ∈ W) {v : Fin 3 → K} (hv : v ∈ W) {i : Fin 3} (hi : v i ≠ 0) :
    Pi.single i (1 : K) ∈ W :=
  _root_.UpperTheory.Reformulated.B.SingleMemSubmodule.single_mem d hd W hW hv hi
private theorem le_of_single {W W' : Submodule K (Fin 3 → K)} (h : ∀ v ∈ W, ∀ i, v i ≠ 0 → Pi.single i (1 : K) ∈ W') :
    W ≤ W' := fun v hv => by
  rw [pi_eq_sum_univ' v]
  refine W'.sum_mem fun i _ => ?_
  by_cases hi : v i = 0
  · rw [hi, zero_smul]; exact W'.zero_mem
  · exact W'.smul_mem _ (h v hv i hi)
set_option synthInstance.maxSize 1000 in
private theorem comb' : ∀ P : Fin 3 → Bool, (∃ i, P i = true) → (∃ i, ¬P i = true) → ∀ Q : Fin 3 → Bool, (∃ i, Q i = true) →
    (∃ i, ¬Q i = true) → (∃ i, P i = true ∧ ¬Q i = true) →
    (∃ i, P i = true ∧ ∀ j, j ≠ i → ¬P j = true) ∨ (∃ i, Q i = true ∧ ∀ j, j ≠ i → ¬Q j = true) ∨
      ∃ i, (P i = true ∧ Q i = true) ∧ ∀ j, j ≠ i → ¬(P j = true ∧ Q j = true) := by decide
private theorem comb : ∀ P Q : Fin 3 → Prop, (∃ i, P i) → (∃ i, ¬P i) → (∃ i, Q i) → (∃ i, ¬Q i) → (∃ i, P i ∧ ¬Q i) →
    (∃ i, P i ∧ ∀ j, j ≠ i → ¬P j) ∨ (∃ i, Q i ∧ ∀ j, j ≠ i → ¬Q j) ∨ ∃ i, (P i ∧ Q i) ∧ ∀ j, j ≠ i → ¬(P j ∧ Q j) := by
  intro P Q
  classical
  have := fun h h' => comb' (fun i => decide (P i)) h h' fun i => decide (Q i)
  simp only [decide_eq_true_eq] at this
  exact this
private theorem exists_line (H U : Subgroup G) (hUH : U ≤ H) [hn : U.Normal] (a : G → Matrix (Fin 3) (Fin 3) K)
    (hm : ∀ g ∈ H, ∀ h ∈ H, a (g * h) = a g * a h) (h1 : a 1 = 1) {u : G} (hu : u ∈ U) (d : Fin 3 → K)
    (hd : Function.Injective d) (hud : a u = diagonal d) (hH : MatIrr H a) (hU : ¬MatIrr U a) :
    ∃ i, ∀ s ∈ U, ∀ j, j ≠ i → a s j i = 0 := by
  have key : ∀ W : Submodule K (Fin 3 → K), (∀ g ∈ U, ∀ v ∈ W, a g *ᵥ v ∈ W) →
      ∀ v ∈ W, ∀ i, v i ≠ 0 → Pi.single i (1 : K) ∈ W := fun W hW v hv i hi =>
    single_mem d hd W (fun v hv => hud ▸ hW u hu v hv) hv hi
  have fin : ∀ W : Submodule K (Fin 3 → K), (∀ g ∈ U, ∀ v ∈ W, a g *ᵥ v ∈ W) →
      (∃ i, Pi.single i (1 : K) ∈ W ∧ ∀ j, j ≠ i → ¬Pi.single j (1 : K) ∈ W) → ∃ i, ∀ s ∈ U, ∀ j, j ≠ i → a s j i = 0 :=
    fun W hW ⟨i, hi, hi'⟩ => ⟨i, fun s hs j hj => by
      by_contra hc
      exact hi' j hj (key W hW _ (hW s hs _ hi) j (by simpa using hc))⟩
  have ne1 : ∀ W : Submodule K (Fin 3 → K), (∀ g ∈ U, ∀ v ∈ W, a g *ᵥ v ∈ W) → W ≠ ⊥ →
      ∃ i, Pi.single i (1 : K) ∈ W := fun W hW hb => by
    obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff W).1 hb
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    exact ⟨i, key W hW v hv i hi⟩
  have ne2 : ∀ W : Submodule K (Fin 3 → K), W ≠ ⊤ → ∃ i, ¬Pi.single i (1 : K) ∈ W := fun W ht => by
    by_contra hc
    push Not at hc
    exact ht (top_le_iff.1 (le_of_single fun _ _ i _ => hc i))
  unfold MatIrr at hU
  push Not at hU
  obtain ⟨W, hW, hb, ht⟩ := hU
  obtain ⟨g, hg, v, hv, hgv⟩ : ∃ g ∈ H, ∃ v ∈ W, a g *ᵥ v ∉ W := by
    by_contra hc
    push Not at hc
    exact (hH W hc).elim hb ht
  have hinv : ∀ w, a g *ᵥ (a g⁻¹ *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, ← hm g hg _ (H.inv_mem hg), mul_inv_cancel, h1, one_mulVec]
  set W' := W.comap (mulVecLin (a g)) with hW'
  have hm' : ∀ w, w ∈ W' ↔ a g *ᵥ w ∈ W := fun _ => Iff.rfl
  have hs' : ∀ s ∈ U, ∀ w ∈ W', a s *ᵥ w ∈ W' := fun s hs w hw => by
    have h2 := hn.conj_mem s hs g
    rw [hm', mulVec_mulVec, ← hm g hg s (hUH hs), show g * s = g * s * g⁻¹ * g by group, hm _ (hUH h2) g hg,
      ← mulVec_mulVec]
    exact hW _ h2 _ hw
  have hb' : W' ≠ ⊥ := fun h => hb ((Submodule.eq_bot_iff W).2 fun w hw => by
    have : a g⁻¹ *ᵥ w ∈ W' := by rw [hm', hinv]; exact hw
    rw [h, Submodule.mem_bot] at this
    rw [← hinv w, this, mulVec_zero])
  have ht' : W' ≠ ⊤ := fun h => hgv ((hm' v).1 (h ▸ Submodule.mem_top))
  have hle : ∃ i, Pi.single i (1 : K) ∈ W ∧ ¬Pi.single i (1 : K) ∈ W' := by
    by_contra hc
    push Not at hc
    exact hgv (le_of_single (W' := W') (fun v hv i hi => hc i (key W hW v hv i hi)) hv)
  rcases comb _ _ (ne1 W hW hb) (ne2 W ht) (ne1 W' hs' hb') (ne2 W' ht') hle with h | h | h
  · exact fin W hW h
  · exact fin W' hs' h
  · exact fin (W ⊓ W') (fun s hs w hw => ⟨hW s hs w hw.1, hs' s hs w hw.2⟩) h
private theorem coord {H : Subgroup G} {a : G → Matrix (Fin 3) (Fin 3) K} (hH : MatIrr H a) (P : Fin 3 → Prop)
    (h : ∀ g ∈ H, ∀ i j, P i → ¬P j → a g j i = 0) {i : Fin 3} (hi : P i) (j : Fin 3) : P j := by
  by_contra hj
  have := hH (Submodule.pi {j | ¬P j} fun _ => ⊥) fun g hg v hv j hj => by
    refine (Submodule.mem_bot K).2 ?_
    show ∑ i, a g j i * v i = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : P i
    · rw [h g hg i j hi hj, zero_mul]
    · rw [(Submodule.mem_bot K).1 (hv i hi), mul_zero]
  rcases this with h0 | h0
  · have h1 : Pi.single i (1 : K) ∈ Submodule.pi {j | ¬P j} fun _ => (⊥ : Submodule K K) := fun k hk =>
      (Submodule.mem_bot K).2 (Pi.single_eq_of_ne (fun e : k = i => hk (e ▸ hi)) _)
    rw [h0, Submodule.mem_bot] at h1
    simpa using congrFun h1 i
  · have h1 : (fun _ => (1 : K)) ∈ Submodule.pi {j | ¬P j} fun _ => (⊥ : Submodule K K) := h0 ▸ Submodule.mem_top
    simpa using h1 j hj
private theorem perm1 : ∀ p : Fin 3 → Fin 3, Function.Injective p → (∀ i, p i ≤ i) → ∀ i, p i = i := by decide
private theorem perm2 : ∀ p : Fin 3 → Fin 3, Function.Injective p → p 0 ≠ 0 → ∀ i, p i = i →
    ∀ q : Fin 3 → Fin 3, Function.Injective q → q i ≠ i → (∀ j, q j ≠ j) ∨ ∀ j, p (q j) ≠ j := by decide
private theorem core (H U : Subgroup G) (hUH : U ≤ H) [hn : U.Normal] (a : G → Matrix (Fin 3) (Fin 3) K)
    (hm : ∀ g ∈ H, ∀ h ∈ H, a (g * h) = a g * a h) (h1 : a 1 = 1) {u : G} (hu : u ∈ U) (d : Fin 3 → K)
    (hd : Function.Injective d) (hud : a u = diagonal d) (hH : MatIrr H a) (hU : ¬MatIrr U a)
    {x : G} (hx : x ∈ H) (hxu : ∀ i j, j < i → a x i j = 0) : ∃ g ∈ H, ∀ n : ℕ, (a (g * x ^ n)).trace = 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_line H U hUH a hm h1 hu d hd hud hH hU
  set L : Fin 3 → Prop := fun i => ∀ s ∈ U, ∀ j, j ≠ i → a s j i = 0 with hL
  have hc : ∀ g ∈ H, ∀ i, L i → ∀ s ∈ U, ∃ c, ∀ k, (a s * a g) k i = a g k i * c := fun g hg i hi s hs => by
    have h2 := hn.conj_mem' s hs g
    refine ⟨a (g⁻¹ * s * g) i i, fun k => ?_⟩
    rw [← hm s (hUH hs) g hg, show s * g = g * (g⁻¹ * s * g) by group, hm g hg _ (hUH h2), mul_apply,
      Finset.sum_eq_single i (fun b _ hb => by rw [hi _ h2 b hb, mul_zero]) (by simp)]
  have hone : ∀ g ∈ H, ∀ i, L i → ∀ j, a g j i ≠ 0 → ∀ k, k ≠ j → a g k i = 0 := fun g hg i hi j hj k hk => by
    by_contra h
    obtain ⟨c, e⟩ := hc g hg i hi u hu
    simp only [hud, diagonal_mul, mul_comm (d _)] at e
    exact hk (hd ((mul_left_cancel₀ h (e k)).trans (mul_left_cancel₀ hj (e j)).symm))
  have hall : ∀ j, L j := coord hH L (fun g hg i j hi hj => by
    by_contra h
    refine hj fun s hs k hk => ?_
    obtain ⟨c, e⟩ := hc g hg i hi s hs
    have e' := e k
    rw [hone g hg i hi j h k hk, zero_mul, mul_apply,
      Finset.sum_eq_single j (fun b _ hb => by rw [hone g hg i hi j h b hb, mul_zero]) (by simp)] at e'
    exact (mul_eq_zero.1 e').resolve_right h) hi₀
  have hex : ∀ g : G, ∀ i, ∃ j, g ∈ H → a g j i ≠ 0 := fun g i => by
    by_contra h
    push Not at h
    have hg := (h 0).1
    have e := congrFun (congrFun (hm _ (H.inv_mem hg) g hg) i) i
    rw [inv_mul_cancel, h1, mul_apply] at e
    simp [fun j => (h j).2] at e
  choose σ hσ using hex
  have hiff : ∀ g ∈ H, ∀ i j, a g j i ≠ 0 → σ g i = j := fun g hg i j h => by
    by_contra h'
    exact hσ g i hg (hone g hg i (hall i) j h _ h')
  have hmul : ∀ g ∈ H, ∀ h ∈ H, ∀ i, σ (g * h) i = σ g (σ h i) := fun g hg h hh i => by
    refine hiff _ (H.mul_mem hg hh) _ _ ?_
    rw [hm g hg h hh, mul_apply, Finset.sum_eq_single (σ h i)
      (fun b _ hb => by rw [hone h hh i (hall i) _ (hσ h i hh) b hb, mul_zero]) (by simp)]
    exact mul_ne_zero (hσ g _ hg) (hσ h i hh)
  have hσ1 : ∀ i, σ 1 i = i := fun i => hiff 1 H.one_mem i i (by simp [h1])
  have hinj : ∀ g ∈ H, Function.Injective (σ g) := fun g hg =>
    Function.LeftInverse.injective (g := σ g⁻¹) fun i => by
      rw [← hmul _ (H.inv_mem hg) g hg, inv_mul_cancel, hσ1]
  have hmv : ∀ i, ∃ g ∈ H, σ g i ≠ i := fun i => by
    by_contra h
    push Not at h
    have := coord hH (· = i) (fun g hg k j hk hj => by
      by_contra h'
      exact hj ((hiff g hg k j h').symm.trans (by rw [hk, h g hg])) ) rfl (i + 1)
    exact (f3 i).1 this.symm
  have hx1 := perm1 _ (hinj x hx) fun i => not_lt.1 fun h => hσ x i hx (hxu _ _ h)
  have hxn : ∀ (n : ℕ) i, σ (x ^ n) i = i := fun n i => by
    induction n with
    | zero => rw [pow_zero, hσ1]
    | succ n ih => rw [pow_succ, hmul _ (H.pow_mem hx n) x hx, hx1, ih]
  obtain ⟨g, hg, hder⟩ : ∃ g ∈ H, ∀ j, σ g j ≠ j := by
    obtain ⟨p, hp, hp0⟩ := hmv 0
    by_cases h : ∀ j, σ p j ≠ j
    · exact ⟨p, hp, h⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨q, hq, hqi⟩ := hmv i
    rcases perm2 _ (hinj p hp) hp0 i hi _ (hinj q hq) hqi with h | h
    · exact ⟨q, hq, h⟩
    · exact ⟨p * q, H.mul_mem hp hq, fun j => by rw [hmul p hp q hq]; exact h j⟩
  refine ⟨g, hg, fun n => Finset.sum_eq_zero fun i _ => ?_⟩
  by_contra h
  have := hiff _ (H.mul_mem hg (H.pow_mem hx n)) i i h
  rw [hmul g hg _ (H.pow_mem hx n), hxn] at this
  exact hder i this
private theorem irr_conj {H : Subgroup G} {a : G → Matrix (Fin 3) (Fin 3) K} (hH : MatIrr H a)
    {M M' : Matrix (Fin 3) (Fin 3) K} (h : M * M' = 1) (h' : M' * M = 1) : MatIrr H fun g => M' * a g * M := by
  intro W hW
  have e : ∀ w, M' *ᵥ (M *ᵥ w) = w := fun w => by rw [mulVec_mulVec, h', one_mulVec]
  have hm : ∀ w, w ∈ W.comap (mulVecLin M') ↔ M' *ᵥ w ∈ W := fun _ => Iff.rfl
  refine (hH (W.comap (mulVecLin M')) fun g hg v hv => ?_).imp (fun h0 => ?_) fun h0 => ?_
  · have := hW g hg _ ((hm v).1 hv)
    rw [mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one, ← mulVec_mulVec] at this
    exact this
  · refine (Submodule.eq_bot_iff W).2 fun w hw => ?_
    have : M *ᵥ w ∈ W.comap (mulVecLin M') := by rw [hm, e]; exact hw
    rw [h0, Submodule.mem_bot] at this
    rw [← e w, this, mulVec_zero]
  · refine top_le_iff.1 fun w _ => ?_
    rw [← e w, ← hm, h0]
    exact Submodule.mem_top
private theorem diagonalise (T : Matrix (Fin 3) (Fin 3) K) (hT : T.BlockTriangular id) (hd : Function.Injective T.diag) :
    ∃ n n' : Matrix (Fin 3) (Fin 3) K, n * n' = 1 ∧ n' * n = 1 ∧ n.BlockTriangular id ∧ n'.BlockTriangular id ∧
      n' * T * n = diagonal T.diag := by
  have h1 : T 1 1 - T 0 0 ≠ 0 := sub_ne_zero.2 fun h => absurd (hd h) (by decide)
  have h2 : T 2 2 - T 1 1 ≠ 0 := sub_ne_zero.2 fun h => absurd (hd h) (by decide)
  have h3 : T 2 2 - T 0 0 ≠ 0 := sub_ne_zero.2 fun h => absurd (hd h) (by decide)
  have z1 : T 1 0 = 0 := hT (by decide)
  have z2 : T 2 0 = 0 := hT (by decide)
  have z3 : T 2 1 = 0 := hT (by decide)
  obtain ⟨p, hp⟩ : ∃ p, p * (T 1 1 - T 0 0) = T 0 1 := ⟨_, div_mul_cancel₀ _ h1⟩
  obtain ⟨r, hr⟩ : ∃ r, r * (T 2 2 - T 1 1) = T 1 2 := ⟨_, div_mul_cancel₀ _ h2⟩
  obtain ⟨q, hq⟩ : ∃ q, q * (T 2 2 - T 0 0) = T 0 2 + T 0 1 * r := ⟨_, div_mul_cancel₀ _ h3⟩
  have e : (!![1, -p, p * r - q; 0, 1, -r; 0, 0, 1] : Matrix (Fin 3) (Fin 3) K) * !![1, p, q; 0, 1, r; 0, 0, 1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]
    ring
  refine ⟨!![1, p, q; 0, 1, r; 0, 0, 1], !![1, -p, p * r - q; 0, 1, -r; 0, 0, 1], mul_eq_one_comm.1 e, e, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · have : T * !![1, p, q; 0, 1, r; 0, 0, 1] = !![1, p, q; 0, 1, r; 0, 0, 1] * diagonal T.diag := by
      ext i j
      rw [mul_diagonal]
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three, z1, z2, z3]
      · linear_combination -hp
      · linear_combination -hq
      · linear_combination -hr
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, e, Matrix.one_mul]
private theorem core' (H U : Subgroup G) (hUH : U ≤ H) [U.Normal] (a : G → Matrix (Fin 3) (Fin 3) K)
    (hm : ∀ g ∈ H, ∀ h ∈ H, a (g * h) = a g * a h) (h1 : a 1 = 1) {M M' : Matrix (Fin 3) (Fin 3) K}
    (h : M * M' = 1) (h' : M' * M = 1) {u : G} (hu : u ∈ U) (hut : (M' * a u * M).BlockTriangular id)
    (hd : Function.Injective (M' * a u * M).diag) (hH : MatIrr H a) (hU : ¬MatIrr U a)
    {x : G} (hx : x ∈ H) (hxu : (M' * a x * M).BlockTriangular id) : ∃ g ∈ H, ∀ n : ℕ, (a (g * x ^ n)).trace = 0 := by
  obtain ⟨n, n', e, e', t, t', hn⟩ := diagonalise _ hut hd
  have f : M * n * (n' * M') = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc n, e, Matrix.one_mul, h]
  have f' : n' * M' * (M * n) = 1 := mul_eq_one_comm.1 f
  have as : ∀ X : Matrix (Fin 3) (Fin 3) K, n' * M' * X * (M * n) = n' * (M' * X * M) * n := fun X => by
    simp only [Matrix.mul_assoc]
  obtain ⟨g, hg, hz⟩ := core H U hUH (fun g => n' * M' * a g * (M * n)) (fun g hg k hk => by
      rw [hm g hg k hk, Matrix.mul_assoc _ (M * n), ← Matrix.mul_assoc (M * n), ← Matrix.mul_assoc (M * n), f]
      simp only [Matrix.mul_assoc, Matrix.one_mul])
    (by rw [h1, Matrix.mul_one, f']) hu _ hd ((as _).trans hn) (irr_conj hH f f') (fun hc => hU (by
      have := irr_conj hc f' f
      convert this using 2 with g
      rw [← Matrix.mul_assoc (M * n), ← Matrix.mul_assoc (M * n), f, Matrix.one_mul, Matrix.mul_assoc, f, Matrix.mul_one]))
    hx (fun i j hij => by rw [as]; exact (t'.mul hxu).mul t hij)
  refine ⟨g, hg, fun k => ?_⟩
  have := hz k
  rwa [trace_mul_cycle, f, Matrix.one_mul] at this
end Abstract
private theorem roots {k : Type} [Field k] (a b : kˣ) (h : ∀ n : ℕ, ((a * b ^ n : kˣ) : k) + 1 + (((a * b ^ n)⁻¹ : kˣ) : k) = 0) :
    (b : k) ^ 2 - 1 = 0 := by
  have h' : ∀ n : ℕ, ((a : k) * b ^ n) ^ 2 + a * b ^ n + 1 = 0 := fun n => by
    have e := (a * b ^ n).mul_inv
    have e' := h n
    rw [Units.val_mul, Units.val_pow_eq_pow_val] at e e'
    linear_combination ((a : k) * b ^ n) * e' - e
  by_contra hb
  have hb1 : (b : k) - 1 ≠ 0 := fun e => hb (by linear_combination ((b : k) + 1) * e)
  have e1 : (a : k) * b + a + 1 = 0 := mul_left_cancel₀ (mul_ne_zero a.ne_zero hb1) (by linear_combination h' 1 - h' 0)
  have e2 : (a : k) * b ^ 2 + a + 1 = 0 := mul_left_cancel₀ (mul_ne_zero a.ne_zero hb) (by linear_combination h' 2 - h' 0)
  exact mul_ne_zero (mul_ne_zero a.ne_zero b.ne_zero) hb1 (by linear_combination e2 - e1)
private theorem conj_mat {G R : Type} [Group G] [CommRing R] (h : GL (Fin 3) R) (r : G →* GG 3 R) {g : G}
    (hg : (r g).right = 1) : (conjBy h r g).mat = (h : Matrix _ _ R) * (r g).mat * ((h⁻¹ : GL (Fin 3) R) : Matrix _ _ R) := by
  simp [conjBy, GG.mat, hg]
private theorem frame {O A K G : Type} [CommRing O] [IsLocalRing O] [CommRing A] [IsLocalRing A] [Algebra O A] [Field K]
    [Algebra O K] [FaithfulSMul O K] [Group G] (j : A →ₐ[O] K) (hj : Function.Injective j) (η : G →* ℤˣ) (Ψ : G →* Oˣ)
    (D : Subgroup G) (I : Subgroup D) (r' : G →* GG 3 A) (hpt : Red η Ψ r')
    (ht : CondT (η.comp D.subtype) (Ψ.comp D.subtype) I (r'.comp D.subtype))
    (hI : TypeI η (UpperTheory.V.UnitaryThreeInertia.push j r')) (U : Subgroup G) [U.Normal]
    (hU : U ≤ η.ker) (x : D) (hx : η x = 1) (hx' : IsUnit ((Ψ x : O) ^ 2 - 1))
    (u : D) (hu : u ∈ I) (huU : u.1 ∈ U) (hu' : Ψ u ^ 2 ≠ 1) : MatIrr U (mats (UpperTheory.V.UnitaryThreeInertia.push j r')) := by
  by_contra hc
  obtain ⟨h, -, htri⟩ := ht
  set P : GL (Fin 3) K := GeneralLinearGroup.map (j : A →+* K) h⁻¹ with hP
  have em : ∀ s, mats (UpperTheory.V.UnitaryThreeInertia.push j r') s = (r' s).mat.map j := fun _ => rfl
  have key : ∀ s : D, η s = 1 → (P : Matrix _ _ K) * mats (UpperTheory.V.UnitaryThreeInertia.push j r') s * ((P⁻¹ : GL (Fin 3) K) : Matrix _ _ K) =
      (conjBy h⁻¹ (r'.comp D.subtype) s).mat.map j := fun s hs => by
    rw [conj_mat h⁻¹ (r'.comp D.subtype) (g := s) ((hpt.mult _).trans hs), hP, ← map_inv, em]
    symm
    refine (Matrix.map_mul (f := (j : A →+* K))).trans ?_
    rw [Matrix.map_mul]
    rfl
  have tri : ∀ s : D, η s = 1 →
      ((P : Matrix _ _ K) * mats (UpperTheory.V.UnitaryThreeInertia.push j r') s * ((P⁻¹ : GL (Fin 3) K) : Matrix _ _ K)).BlockTriangular id :=
    fun s hs i j hij => by
    rw [key s hs, map_apply, htri.tri s hs i j (by
      have : (j : ℕ) < i := hij
      simp only [wt, wt1]
      omega), map_zero]
  have hu1 : η u = 1 := hU huU
  have hinj : Function.Injective
      ((P : Matrix _ _ K) * mats (UpperTheory.V.UnitaryThreeInertia.push j r') u * ((P⁻¹ : GL (Fin 3) K) : Matrix _ _ K)).diag := by
    intro i j hij
    rw [diag_apply, diag_apply, key u hu1, map_apply, map_apply, htri.ine u hu hu1, htri.ine u hu hu1,
      AlgHom.commutes, AlgHom.commutes] at hij
    have e : Ψ u ^ wt1 i = Ψ u ^ wt1 j := Units.ext (FaithfulSMul.algebraMap_injective O K hij)
    generalize Ψ u = y at e hu'
    have h1 : y ≠ 1 := fun h => hu' (by rw [h, one_pow])
    have h2 : y ≠ y⁻¹ := fun h => hu' (by rw [sq, ← eq_inv_iff_mul_eq_one]; exact h)
    fin_cases i <;> fin_cases j <;> simp [wt1, h1, h2, h1.symm, h2.symm] at e ⊢
  obtain ⟨g, hg, hz⟩ := core' η.ker U hU (mats (UpperTheory.V.UnitaryThreeInertia.push j r')) (fun a ha b _ => by
      have : (UpperTheory.V.UnitaryThreeInertia.push j r' a).right = 1 := (hpt.mult a).trans ha
      simp only [mats, GG.mat, map_mul, SemidirectProduct.mul_left, this, sgnAct_one, Units.val_mul])
    (by simp only [mats, GG.mat, map_one, SemidirectProduct.one_left, Units.val_one]) P.inv_mul P.mul_inv huU (tri u hu1) hinj
    hI hc (x := x.1) hx (tri x hx)
  let φ : O →+* ResidueField A := (residue A).comp (algebraMap O A)
  refine (hx'.map φ).ne_zero ?_
  rw [map_sub, map_pow, map_one]
  refine roots (Units.map φ.toMonoidHom (Ψ g)) (Units.map φ.toMonoidHom (Ψ x)) fun n => ?_
  have e := hz n
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_inv]
  generalize g * x.1 ^ n = y at e
  have e1 : (r' y).mat.trace = 0 := by
    refine hj ?_
    rw [map_zero, ← e, trace, trace, map_sum]
    rfl
  have e2 : ∀ i, residue A ((r' y).mat i i) = φ ((r0 η Ψ y).mat i i) := fun i =>
    Ideal.Quotient.eq.2 (hpt.red y i i)
  have e3 := congrArg (residue A) e1
  rw [trace_fin_three, map_add, map_add, e2, e2, e2, map_zero] at e3
  simpa [GG.mat, tor_val, wt1] using e3
end SlopeTestRemainingChoices
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V
end

set_option autoImplicit false
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V
namespace UpperTheory.V.Pr
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) (g₁ : G ℚ Ω), D.Marked g₁ →
    ∀ (B : ValuationSubring Ω), B.valuation (l : Ω) < 1 → ∀ (A : Subalgebra c.O (PadicAlgCl l)) [IsDiscreteValuationRing A] [Module.Finite c.O A] (r : G ℚ Ω →* GG 3 A), OrdPt l D.η D.Ψ D.cc g₁ B r → TypeI D.η (UnitaryThreeInertia.push A.val r) →
      ∀ V : Subgroup (G ℚ Ω), IsOpen (V : Set (G ℚ Ω)) → V ≤ D.η.ker → MatIrr V (mats (UnitaryThreeInertia.push A.val r)) := by
  intro Ω _ _ _ K _ _ _ l hl c N _ e ψ D g₁ _ B hv A _ _ r hr hI U hU hUη
  have : IsGalois ℚ Ω := IsAlgClosure.isGalois ℚ Ω
  have : CompactSpace (G ℚ Ω) := inferInstanceAs (CompactSpace (Ω ≃ₐ[ℚ] Ω))
  have : Finite (G ℚ Ω ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨hη, x, hx, hx'⟩ := (dat_facts D).2.2.2.2.2.2.2.2.2.2 B hv
  have hu : IsUnit (1 + (l : ℤ_[l])) := by
    simpa using isUnit_one_sub_self_of_mem_nonunits (-(l : ℤ_[l])) (by simpa using PadicInt.prime_p.not_unit)
  obtain ⟨σ, hσ, hσ'⟩ := GlobalTheory.CycInertia.cycZ_Ine_surjective Ω l B hv hu.unit
  set m := U.normalCore.index * Nat.card (ZMod N)ˣ with hm
  have hm0 : m ≠ 0 := mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Nat.card_pos.ne'
  have hσm : σ ^ m ∈ Ine (F := ℚ) B := pow_mem hσ m
  have key := frame A.val Subtype.val_injective D.η D.Ψ _ _ r hr.red hr.ord hI U.normalCore
    (U.normalCore_le.trans hUη) ⟨x, Ine_le_Dec B hx⟩ (hη hx) hx' ⟨σ ^ m, Ine_le_Dec B hσm⟩
    (by rw [Subgroup.mem_subgroupOf]; exact hσm)
    (by
      show σ ^ m ∈ _
      rw [hm, pow_mul]
      exact pow_mem (Subgroup.pow_index_mem _ σ) _)
    (by
      show Chr.Psi l e (Chr.dirG ℚ Ω ψ) (σ ^ m) ^ 2 ≠ 1
      have h1 : Chr.dirG ℚ Ω ψ (σ ^ m) = 1 := by
        rw [Chr.dirG, MonoidHom.comp_apply, map_pow, hm, pow_mul', pow_card_eq_one', one_pow, map_one]
      rw [Chr.Psi, MonoidHom.mul_apply, h1, mul_one, MonoidHom.zpow_apply, zpow_natCast, map_pow, ← pow_mul,
        ← pow_mul]
      intro h
      have h2 := congrArg (fun y : (c.O)ˣ => ((y : c.O) : PadicAlgCl l)) h
      simp only [Base.chiO, MonoidHom.comp_apply, hσ', Units.val_pow_eq_pow_val, Units.coe_map, IsUnit.unit_spec] at h2
      have h3 : (((1 + l) ^ (m * (e * 2)) : ℕ) : PadicAlgCl l) = (1 : ℕ) := by simpa using h2
      have h4 := Nat.cast_injective h3
      have := D.gd.e_pos
      have := hl.out.pos
      rw [Nat.pow_eq_one] at h4
      rcases h4 with h4 | h4
      · omega
      · exact mul_ne_zero hm0 (by omega) h4)
  exact fun W hW => key W fun g hg => hW g (U.normalCore_le hg)
end UpperTheory.V.Pr
