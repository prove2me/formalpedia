-- Prove2me | solution 1 for UpperTheory.V.Pa.fixBd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:03:50.202068+00:00
-- url     : https://prove2.me/submissions/f47c3d36-2507-461e-89f3-32a1b0440a82

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_FinAm
import Definitions.hex_28.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LemmaB
import Definitions.hex_6e.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CardEqPowLength
import Definitions.hex_c4.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_FixBdQZero
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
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
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_81.hex_7b.Thm_GlobalTheory_Published_TameSymbol_of_equiv
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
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
import Theorems.hex_4b.hex_0b.Thm_P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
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
import Theorems.hex_63.hex_fe.Thm_UpperTheory_V_Af_BlochKatoSelmerVanishes_of_surjective
import Theorems.hex_8c.hex_c7.Thm_UpperTheory_V_Af_IsAdOf_of_surjective
import Theorems.hex_ea.hex_ae.Thm_UpperTheory_V_Af_IsBK_of_surjective
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_00.hex_52.Thm_UpperTheory_V_AlgebraTools_card_eq_pow_length
import Theorems.hex_e7.hex_9a.Thm_UpperTheory_V_AlgebraTools_lemma_B
import Theorems.hex_da.hex_32.Thm_UpperTheory_V_Pa_DD_map_a
import Theorems.hex_79.hex_88.Thm_UpperTheory_V_Pa_DD_map_ep
import Theorems.hex_f5.hex_5d.Thm_UpperTheory_V_Pa_DD_map_eta
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_07.hex_50.Thm_UpperTheory_V_W_Det_mem_ker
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
attribute [local simp] P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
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
attribute [local simp] UpperTheory.V.Pa.DD.map_a
attribute [local simp] UpperTheory.V.Pa.DD.map_ep
attribute [local simp] UpperTheory.V.Pa.DD.map_eta
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
private theorem fixBd_abs {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Finite (IsLocalRing.ResidueField A)] {E S : Type} [AddCommGroup E] [Module A E] [Module.Finite A E]
    (f : S → E →ₗ[A] E) : ∃ C : ℕ, ∀ (m : ℕ) (E' : Type) [AddCommGroup E'] [Module A E'] (r : E →ₗ[A] E')
      (T : Set E'), LinearMap.ker r = IsLocalRing.maximalIdeal A ^ m • (⊤ : Submodule A E) →
      (∀ Y ∈ T, ∃ Z, r Z = Y ∧ ∀ s, r (f s Z) = 0) →
      T.ncard ≤ Nat.card (IsLocalRing.ResidueField A) ^
        (m * Module.finrank A (⨅ s, LinearMap.ker (f s) : Submodule A E) + C) := by
  obtain ⟨e, he⟩ := UpperTheory.V.AlgebraTools.lemma_B f
  refine ⟨e, ?_⟩
  intro m E' _ _ r T hker hT
  set p := IsLocalRing.maximalIdeal A ^ m • (⊤ : Submodule A E) with hp
  set W := ⨅ s, Submodule.comap (f s) p with hW
  have hle := he m
  have hne : Module.length A (Submodule.map p.mkQ W) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.coe_ne_top _) hle
  obtain ⟨hfin_iff, hcard⟩ := UpperTheory.V.AlgebraTools.card_eq_pow_length (A := A) (X := Submodule.map p.mkQ W)
  have hfin : Finite (Submodule.map p.mkQ W) := hfin_iff.2 hne
  have hfs : (Submodule.map p.mkQ W : Set (E ⧸ p)).Finite := Set.finite_coe_iff.1 hfin
  let r' := p.liftQ r (le_of_eq hker.symm)
  have hinj : Function.Injective r' :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' (p := p) (f := r) hker.symm)
  have hsub : T ⊆ r' '' (Submodule.map p.mkQ W : Set (E ⧸ p)) := by
    intro Y hY
    obtain ⟨Z, hZ, hZs⟩ := hT Y hY
    refine ⟨p.mkQ Z, ⟨Z, ?_, rfl⟩, ?_⟩
    · rw [SetLike.mem_coe, hW, Submodule.mem_iInf]
      intro s
      rw [Submodule.mem_comap, ← hker, LinearMap.mem_ker]
      exact hZs s
    · simp [r', hZ]
  have htoNat : (Module.length A (Submodule.map p.mkQ W)).toNat ≤
      m * Module.finrank A (⨅ s, LinearMap.ker (f s) : Submodule A E) + e := by
    have h1 : (((Module.length A (Submodule.map p.mkQ W)).toNat : ℕ) : ℕ∞) ≤
        ((Module.finrank A (⨅ s, LinearMap.ker (f s) : Submodule A E) * m + e : ℕ) : ℕ∞) := by
      rw [ENat.coe_toNat hne]
      exact hle
    rw [mul_comm]
    exact Nat.cast_le.1 h1
  calc T.ncard ≤ (r' '' (Submodule.map p.mkQ W : Set (E ⧸ p))).ncard :=
        Set.ncard_le_ncard hsub (hfs.image _)
    _ = (Submodule.map p.mkQ W : Set (E ⧸ p)).ncard := Set.ncard_image_of_injective _ hinj
    _ = Nat.card (Submodule.map p.mkQ W) := (Nat.card_coe_set_eq _).symm
    _ = Nat.card (IsLocalRing.ResidueField A) ^ (Module.length A (Submodule.map p.mkQ W)).toNat :=
        hcard hfin
    _ ≤ _ := Nat.pow_le_pow_right Nat.card_pos htoNat
private theorem fixBd_fin (A : Type) [CommRing A] (g : ℕ) : Module.Finite A (DD A g) := by
  let L : (A × (Fin g → A)) × ((Fin g → A) × A) →ₗ[A] DD A g :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
      map_add' := fun p q => rfl
      map_smul' := fun c p => by
        rw [fixBd_smul]
        rfl }
  exact Module.Finite.of_surjective L fun y => ⟨((y.a, y.ep), (y.ep', y.eta)), rfl⟩
private theorem fixBd_q_zero {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g : ℕ} (b₁ b₂ b₃ b₄ : Bool)
    (y : DD X g) : fixBd_q A X g b₁ b₂ b₃ b₄ y = 0 ↔ y ∈ ddPart A X g b₁ b₂ b₃ b₄ := by
  have e : fixBd_q A X g b₁ b₂ b₃ b₄ y = ⟨if b₁ then 0 else y.a, fun j => if b₂ then 0 else y.ep j,
      fun j => if b₃ then 0 else y.ep' j, if b₄ then 0 else y.eta⟩ := rfl
  have z1 : (0 : DD X g).a = 0 := rfl
  have z2 : (0 : DD X g).ep = 0 := rfl
  have z3 : (0 : DD X g).ep' = 0 := rfl
  have z4 : (0 : DD X g).eta = 0 := rfl
  show _ ↔ ((b₁ = false → y.a = 0) ∧ (b₂ = false → y.ep = 0) ∧ (b₃ = false → y.ep' = 0) ∧
    (b₄ = false → y.eta = 0))
  rw [e, DD.ext_iff, z1, z2, z3, z4]
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> simp [funext_iff]
private theorem fixBd_q_map {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g : ℕ} (b₁ b₂ b₃ b₄ : Bool)
    (f : A →ₐ[A] X) (y : DD A g) :
    DD.map g f (fixBd_q A A g b₁ b₂ b₃ b₄ y) = fixBd_q A X g b₁ b₂ b₃ b₄ (DD.map g f y) := by
  ext <;> simp [fixBd_q] <;> split_ifs <;> simp
private theorem fixBd_p_zero {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g : ℕ} (n a : ℕ)
    (b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : Bool) (Z : Matrix (Fin n) (Fin n) (DD X g)) :
    fixBd_p n a (fixBd_q A X g b₁ b₂ b₃ b₄) (fixBd_q A X g c₁ c₂ c₃ c₄) Z = 0 ↔
      Z ∈ blkMat n a (ddPart A X g b₁ b₂ b₃ b₄) (ddPart A X g c₁ c₂ c₃ c₄) := by
  have key : ∀ i j, fixBd_p n a (fixBd_q A X g b₁ b₂ b₃ b₄) (fixBd_q A X g c₁ c₂ c₃ c₄) Z i j =
      if (((i : ℕ) < a) ↔ ((j : ℕ) < a)) then fixBd_q A X g b₁ b₂ b₃ b₄ (Z i j)
      else fixBd_q A X g c₁ c₂ c₃ c₄ (Z i j) := fun i j => rfl
  have mem : Z ∈ blkMat n a (ddPart A X g b₁ b₂ b₃ b₄) (ddPart A X g c₁ c₂ c₃ c₄) ↔
      ∀ i j : Fin n, (((i : ℕ) < a ↔ (j : ℕ) < a) → Z i j ∈ ddPart A X g b₁ b₂ b₃ b₄) ∧
        (¬((i : ℕ) < a ↔ (j : ℕ) < a) → Z i j ∈ ddPart A X g c₁ c₂ c₃ c₄) := Iff.rfl
  rw [mem]
  constructor
  · intro hZ i j
    have h0 : fixBd_p n a (fixBd_q A X g b₁ b₂ b₃ b₄) (fixBd_q A X g c₁ c₂ c₃ c₄) Z i j = 0 := by
      rw [hZ]
      rfl
    rw [key] at h0
    constructor
    · intro hc
      rw [if_pos hc] at h0
      exact (fixBd_q_zero _ _ _ _ _).1 h0
    · intro hc
      rw [if_neg hc] at h0
      exact (fixBd_q_zero _ _ _ _ _).1 h0
  · intro hZ
    refine Matrix.ext fun i j => ?_
    rw [key]
    split_ifs with hc
    · exact (fixBd_q_zero _ _ _ _ _).2 ((hZ i j).1 hc)
    · exact (fixBd_q_zero _ _ _ _ _).2 ((hZ i j).2 hc)
private theorem fixBd_surj {A : Type} [CommRing A] (I : Ideal A) (g : ℕ) :
    Function.Surjective (DD.map g (Ideal.Quotient.mkₐ A I)) := by
  intro y
  have hs := Ideal.Quotient.mkₐ_surjective A I
  refine ⟨⟨Function.surjInv hs y.a, fun j => Function.surjInv hs (y.ep j),
    fun j => Function.surjInv hs (y.ep' j), Function.surjInv hs y.eta⟩, ?_⟩
  ext <;> simp only [DD.map_a, DD.map_ep, DD.map_ep', DD.map_eta] <;> exact Function.surjInv_eq hs _
private theorem fixBd_ker {A : Type} [CommRing A] (c : A) (g : ℕ) (y : DD A g) :
    DD.map g (Ideal.Quotient.mkₐ A (Ideal.span {c})) y = 0 ↔ ∃ z, c • z = y := by
  have z1 : (0 : DD (A ⧸ Ideal.span {c}) g).a = 0 := rfl
  have z2 : (0 : DD (A ⧸ Ideal.span {c}) g).ep = 0 := rfl
  have z3 : (0 : DD (A ⧸ Ideal.span {c}) g).ep' = 0 := rfl
  have z4 : (0 : DD (A ⧸ Ideal.span {c}) g).eta = 0 := rfl
  have ha : ∀ w : A, Ideal.Quotient.mkₐ A (Ideal.span {c}) w = 0 → ∃ z, c * z = w := by
    intro w hw
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hw
    obtain ⟨z, hz⟩ := hw
    exact ⟨z, by rw [mul_comm]; exact hz⟩
  constructor
  · intro hy
    rw [DD.ext_iff, z1, z2, z3, z4] at hy
    obtain ⟨h1, h2, h3, h4⟩ := hy
    rw [DD.map_a] at h1
    rw [DD.map_eta] at h4
    obtain ⟨za, hza⟩ := ha _ h1
    obtain ⟨zeta, hzeta⟩ := ha _ h4
    have hep : ∀ j, ∃ z, c * z = y.ep j := fun j => ha _ (by
      have hj := congrFun h2 j
      rw [DD.map_ep] at hj
      exact hj)
    have hep' : ∀ j, ∃ z, c * z = y.ep' j := fun j => ha _ (by
      have hj := congrFun h3 j
      rw [DD.map_ep'] at hj
      exact hj)
    choose zep hzep using hep
    choose zep' hzep' using hep'
    refine ⟨⟨za, zep, zep', zeta⟩, ?_⟩
    rw [fixBd_smul]
    ext <;> simp [smul_eq_mul, hza, hzep, hzep', hzeta]
  · rintro ⟨z, rfl⟩
    rw [fixBd_smul]
    ext <;> simp [DD.map_a, DD.map_ep, DD.map_ep', DD.map_eta, z1, z2, z3, z4, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, smul_eq_mul]
end

set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (n : ℕ) (x : NP F n) (k : Kap x) (V : Submodule x.A (Matrix (Fin n) (Fin n) (DD x.A k.g))) (b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : Bool) (S : Type) (e : S → x.A) (P Q : S → Matrix (Fin n) (Fin n) (DD x.A k.g)) (tr : Bool), V = blkMat n x.a (ddPart x.A x.A k.g b₁ b₂ b₃ b₄) (ddPart x.A x.A k.g c₁ c₂ c₃ c₄) → ∃ C : ℕ, ∀ m, {Y : Matrix (Fin n) (Fin n) (DD (x.Am m) k.g) | Y ∈ blkMat n x.a (ddPart x.A (x.Am m) k.g b₁ b₂ b₃ b₄) (ddPart x.A (x.Am m) k.g c₁ c₂ c₃ c₄) ∧ (tr = true → Yᵀ = -Y) ∧ ∀ s, e s • ((P s).map (fun y => ⟨algebraMap x.A (x.Am m) y.a, fun j => algebraMap x.A (x.Am m) (y.ep j), fun j => algebraMap x.A (x.Am m) (y.ep' j), algebraMap x.A (x.Am m) y.eta⟩) * Y * (Q s).map (fun y => ⟨algebraMap x.A (x.Am m) y.a, fun j => algebraMap x.A (x.Am m) (y.ep j), fun j => algebraMap x.A (x.Am m) (y.ep' j), algebraMap x.A (x.Am m) y.eta⟩)) = Y}.ncard ≤ Nat.card x.K ^ (m * Module.finrank x.A (V ⊓ (if tr then LinearMap.ker ((Matrix.transposeLinearEquiv (Fin n) (Fin n) x.A (DD x.A k.g)).toLinearMap + LinearMap.id) else ⊤) ⊓ ⨅ s, LinearMap.ker (e s • ((LinearMap.mulLeft x.A (P s)).comp (LinearMap.mulRight x.A (Q s))) - LinearMap.id) : Submodule x.A (Matrix (Fin n) (Fin n) (DD x.A k.g))) + C) := by
  intro l _ F n x k V b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ S e P Q tr hV
  haveI : Module.Finite x.A (DD x.A k.g) := fixBd_fin x.A k.g
  haveI : Module.Finite x.A (Matrix (Fin n) (Fin n) (DD x.A k.g)) :=
    (inferInstance : Module.Finite x.A (Fin n → Fin n → DD x.A k.g))
  haveI : Finite (IsLocalRing.ResidueField x.A) :=
    Finite.of_equiv x.K (PowerSeries.residueFieldOfPowerSeries).toEquiv.symm
  have hRes : Nat.card (IsLocalRing.ResidueField x.A) = Nat.card x.K :=
    Nat.card_congr (PowerSeries.residueFieldOfPowerSeries).toEquiv
  let f : Option (Option S) → (Matrix (Fin n) (Fin n) (DD x.A k.g) →ₗ[x.A] Matrix (Fin n) (Fin n) (DD x.A k.g)) :=
    fun o => match o with
    | none => fixBd_p n x.a (fixBd_q x.A x.A k.g b₁ b₂ b₃ b₄) (fixBd_q x.A x.A k.g c₁ c₂ c₃ c₄)
    | some none => if tr then (Matrix.transposeLinearEquiv (Fin n) (Fin n) x.A (DD x.A k.g)).toLinearMap + LinearMap.id else 0
    | some (some s) => e s • ((LinearMap.mulLeft x.A (P s)).comp (LinearMap.mulRight x.A (Q s))) - LinearMap.id
  obtain ⟨C, hC⟩ := fixBd_abs (A := x.A) (E := Matrix (Fin n) (Fin n) (DD x.A k.g)) f
  refine ⟨C, ?_⟩
  have hT0 : LinearMap.ker (f (some none)) = (if tr then LinearMap.ker ((Matrix.transposeLinearEquiv (Fin n) (Fin n) x.A (DD x.A k.g)).toLinearMap + LinearMap.id) else ⊤) := by
    show LinearMap.ker (if tr then _ else 0) = _
    split_ifs <;> simp
  have hK : (⨅ o, LinearMap.ker (f o)) = (V ⊓ (if tr then LinearMap.ker ((Matrix.transposeLinearEquiv (Fin n) (Fin n) x.A (DD x.A k.g)).toLinearMap + LinearMap.id) else ⊤) ⊓ ⨅ s, LinearMap.ker (e s • ((LinearMap.mulLeft x.A (P s)).comp (LinearMap.mulRight x.A (Q s))) - LinearMap.id) : Submodule x.A (Matrix (Fin n) (Fin n) (DD x.A k.g))) := by
    ext Z
    have e0 : Z ∈ LinearMap.ker (f none) ↔ Z ∈ V := by
      rw [LinearMap.mem_ker, hV]
      exact fixBd_p_zero n x.a b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ Z
    have e1 : Z ∈ LinearMap.ker (f (some none)) ↔ Z ∈ (if tr then LinearMap.ker ((Matrix.transposeLinearEquiv (Fin n) (Fin n) x.A (DD x.A k.g)).toLinearMap + LinearMap.id) else ⊤) := by
      rw [hT0]
    rw [Submodule.mem_iInf, Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_iInf]
    constructor
    · intro hZ
      exact ⟨⟨e0.1 (hZ none), e1.1 (hZ (some none))⟩, fun s => hZ (some (some s))⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩ o
      rcases o with _ | _ | s
      · exact e0.2 h0
      · exact e1.2 h1
      · exact h2 s
  rw [← hK, ← hRes]
  intro m
  let r : Matrix (Fin n) (Fin n) (DD x.A k.g) →ₗ[x.A] Matrix (Fin n) (Fin n) (DD (x.Am m) k.g) :=
    (x.redD k.g m).mapMatrix.toLinearMap
  have hker : LinearMap.ker r = IsLocalRing.maximalIdeal x.A ^ m • (⊤ : Submodule x.A (Matrix (Fin n) (Fin n) (DD x.A k.g))) := by
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    ext Z
    rw [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · intro hZ
      have h1 : ∀ i j, ∃ z, (PowerSeries.X : x.A) ^ m • z = Z i j := fun i j =>
        (fixBd_ker ((PowerSeries.X : x.A) ^ m) k.g (Z i j)).1 (congrFun (congrFun hZ i) j)
      choose W hW using h1
      exact ⟨Matrix.of W, Submodule.mem_top, Matrix.ext fun i j => hW i j⟩
    · rintro ⟨W, -, rfl⟩
      refine Matrix.ext fun i j => ?_
      exact (fixBd_ker ((PowerSeries.X : x.A) ^ m) k.g _).2 ⟨W i j, rfl⟩
  apply hC m _ r _ hker
  intro Y hY
  have hl : ∀ i j, ∃ z, x.redD k.g m z = Y i j := fun i j => fixBd_surj _ k.g (Y i j)
  choose Z0 hZ0 using hl
  have hZY : r (Matrix.of Z0) = Y := Matrix.ext fun i j => hZ0 i j
  refine ⟨Matrix.of Z0, hZY, ?_⟩
  intro o
  rcases o with _ | _ | s
  · have hp : r (fixBd_p n x.a (fixBd_q x.A x.A k.g b₁ b₂ b₃ b₄) (fixBd_q x.A x.A k.g c₁ c₂ c₃ c₄) (Matrix.of Z0)) =
        fixBd_p n x.a (fixBd_q x.A (x.Am m) k.g b₁ b₂ b₃ b₄) (fixBd_q x.A (x.Am m) k.g c₁ c₂ c₃ c₄) Y := by
      rw [← hZY]
      refine Matrix.ext fun i j => ?_
      show x.redD k.g m (if _ then _ else _) = if _ then _ else _
      split_ifs
      · exact fixBd_q_map _ _ _ _ _ _
      · exact fixBd_q_map _ _ _ _ _ _
    show r (fixBd_p n x.a (fixBd_q x.A x.A k.g b₁ b₂ b₃ b₄) (fixBd_q x.A x.A k.g c₁ c₂ c₃ c₄) (Matrix.of Z0)) = 0
    rw [hp]
    exact (fixBd_p_zero n x.a b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ Y).2 hY.1
  · show r ((if tr then (Matrix.transposeLinearEquiv (Fin n) (Fin n) x.A (DD x.A k.g)).toLinearMap + LinearMap.id else 0 :
        Matrix (Fin n) (Fin n) (DD x.A k.g) →ₗ[x.A] Matrix (Fin n) (Fin n) (DD x.A k.g)) (Matrix.of Z0)) = 0
    split_ifs with htr
    · have ht : r ((Matrix.transposeLinearEquiv (Fin n) (Fin n) x.A (DD x.A k.g)).toLinearMap (Matrix.of Z0)) = Yᵀ := by
        rw [← hZY]
        rfl
      rw [LinearMap.add_apply, map_add, LinearMap.id_apply, hZY, ht, hY.2.1 htr, neg_add_cancel]
    · simp
  · show r ((e s • ((LinearMap.mulLeft x.A (P s)).comp (LinearMap.mulRight x.A (Q s))) - LinearMap.id :
        Matrix (Fin n) (Fin n) (DD x.A k.g) →ₗ[x.A] Matrix (Fin n) (Fin n) (DD x.A k.g)) (Matrix.of Z0)) = 0
    have hm : ∀ M : Matrix (Fin n) (Fin n) (DD x.A k.g), (x.redD k.g m).mapMatrix M = M.map (fun y => ⟨algebraMap x.A (x.Am m) y.a, fun j => algebraMap x.A (x.Am m) (y.ep j), fun j => algebraMap x.A (x.Am m) (y.ep' j), algebraMap x.A (x.Am m) y.eta⟩) := fun M => rfl
    have hZY' : (x.redD k.g m).mapMatrix (Matrix.of Z0) = Y := hZY
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.id_apply]
    show (x.redD k.g m).mapMatrix (e s • (P s * (Matrix.of Z0 * Q s)) - Matrix.of Z0) = 0
    rw [map_sub, map_smul, map_mul, map_mul, hZY', hm (P s), hm (Q s), ← mul_assoc, hY.2.2 s, sub_self]
end UpperTheory.V.Pa
