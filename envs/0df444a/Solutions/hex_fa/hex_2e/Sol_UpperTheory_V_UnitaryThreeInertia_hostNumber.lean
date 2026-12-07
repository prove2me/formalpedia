-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.hostNumber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:33:49.164067+00:00
-- url     : https://prove2.me/submissions/9850ab43-9fea-4e51-ab7d-cfb2d5efb553

import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LevelAt
import Definitions.hex_77.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LevelAway
import Definitions.hex_b0.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CzBasic
import Definitions.hex_8d.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_GaussianFieldRangeEqKerQuarticChar
import Definitions.hex_7f.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostOk
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_92.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_Number
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_CNorm_IsKum_pow_apply
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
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
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_c5.hex_59.Thm_GlobalTheory_MemLoc_FixR_exists_w
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_9c.hex_0b.Thm_GlobalTheory_SplitWeil_HasConductor_ne_one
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
import Theorems.hex_fd.hex_e8.Thm_ReciprocityTheory_Gal_cycZ_of_isFrob
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
import Theorems.hex_72.hex_20.Thm_ReciprocityTheory_Gal_isClosed_NS
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_e1.hex_3f.Thm_Reformulated_AutPerF_BdRPlus_log_mul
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
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Base_galEmbTop
import Theorems.hex_39.hex_b6.Thm_UpperTheory_V_Base_places
import Theorems.hex_bd.hex_bf.Thm_UpperTheory_V_Chr_placesQ
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_95.hex_e1.Thm_UpperTheory_V_UnitaryThreeInertia_gaussian_field_range_eq_ker_quartic_char
import Theorems.hex_24.hex_cb.Thm_UpperTheory_V_UnitaryThreeInertia_hostFrame_ok
import Theorems.hex_98.hex_22.Thm_UpperTheory_V_UnitaryThreeInertia_isCharZeroPt_basic
import Theorems.hex_45.hex_34.Thm_UpperTheory_V_UnitaryThreeInertia_levelAt_of_pt
import Theorems.hex_9b.hex_ef.Thm_UpperTheory_V_UnitaryThreeInertia_levelAway_of_pt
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
open NumberField Matrix IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Aut UpperTheory.V.UnitaryThreeInertia
open IsDedekindDomain
private theorem isFrob_res {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra ℚ Ω] [Algebra K Ω]
    [IsScalarTower ℚ K Ω] (B : ValuationSubring Ω) (q : ℕ) (σ : Formalism.ConjugateSelfDual.G K Ω) :
    IsFrob (F := ℚ) B q (σ.restrictScalars ℚ) ↔ IsFrob B q σ := Iff.rfl
private theorem exists_p (m : ℕ) (hm : 0 < m) : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ 7 ≤ p ∧ ¬ p ∣ m ∧ p ≤ 12 * m := by
  have h : ∃ p : ℕ, p.Prime ∧ p ∣ 12 * m - 1 ∧ p % 4 = 3 := by
    have h3 : (12 * m - 1) % 4 = 3 := by omega
    generalize 12 * m - 1 = n at h3
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hn1 : n ≠ 1 := by omega
      obtain ⟨k, hk⟩ := Nat.minFac_dvd n
      have hp := Nat.minFac_prime hn1
      by_cases h : n.minFac % 4 = 3
      · exact ⟨_, hp, Nat.minFac_dvd n, h⟩
      · have hk3 : k % 4 = 3 := by
          have h1 : n % 4 = (n.minFac % 4) * (k % 4) % 4 := by rw [← Nat.mul_mod, ← hk]
          have : n.minFac % 4 < 4 := Nat.mod_lt _ (by norm_num)
          have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
          generalize n.minFac % 4 = a at *
          generalize k % 4 = b at *
          interval_cases a <;> interval_cases b <;> omega
        have hlt : k < n := by
          have := hp.two_le
          have hk0 : 0 < k := by omega
          nlinarith
        obtain ⟨p, h1, h2, h4⟩ := ih k hlt hk3
        exact ⟨p, h1, h2.trans (Dvd.intro_left _ hk.symm), h4⟩
  obtain ⟨p, hp, hd, h4⟩ := h
  have hle := Nat.le_of_dvd (by omega) hd
  have hn : ¬ p ∣ 12 * m := fun h => by
    have : p ∣ 12 * m - (12 * m - 1) := Nat.dvd_sub h hd
    rw [show 12 * m - (12 * m - 1) = 1 by omega] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  refine ⟨p, hp, h4, ?_, fun h => hn (h.mul_left _), by omega⟩
  have : p ≠ 3 := by
    rintro rfl
    exact hn (Dvd.dvd.mul_right (by norm_num) _)
  omega
private theorem normV_inert {K : Type} [Field K] [NumberField K] (hK : IsQi K) {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (p : 𝓞 K) ∈ w.asIdeal) : normV w = p ^ 2 := by
  have h : normV w = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  have hd : Ideal.absNorm w.asIdeal ∣ p ^ 2 := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hw)
    rwa [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hK.1] at this
  obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow hp).1 hd
  rw [h, e]
  interval_cases j
  · exact absurd (Ideal.absNorm_eq_one_iff.1 (by simpa using e)) w.isPrime.ne_top
  · exfalso
    obtain ⟨i, hi⟩ := hK.2
    have hint : IsIntegral ℤ i := ⟨Polynomial.X ^ 2 + 1, by monicity!, by simp [sq, hi]⟩
    let i' : 𝓞 K := ⟨i, hint⟩
    have hi' : i' * i' = -1 := RingOfIntegers.ext (by rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_mul, map_neg, map_one]; exact hi)
    haveI := w.isMaximal
    letI := Ideal.Quotient.field w.asIdeal
    haveI : Finite (𝓞 K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
    letI := Fintype.ofFinite (𝓞 K ⧸ w.asIdeal)
    have hs : IsSquare (-1 : 𝓞 K ⧸ w.asIdeal) := ⟨Ideal.Quotient.mk _ i', by rw [← map_mul, hi']; simp⟩
    rw [FiniteField.isSquare_neg_one_iff] at hs
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, pow_one] at e
    exact hs (e ▸ h4)
  · rfl
private theorem log_le_of_norm {l : ℕ} [Fact l.Prime] {n : ℤ} (hn : n ≠ 0) :
    -Real.log ‖((n : ℤ) : PadicAlgCl l)‖ ≤ Real.log |(n : ℝ)| := by
  have e : ‖((n : ℤ) : PadicAlgCl l)‖ = ‖((n : ℤ) : ℚ_[l])‖ := by
    rw [← PadicAlgCl.norm_extends, map_intCast]
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| * ‖((n : ℤ) : ℚ_[l])‖ := by
    have hq : ((n : ℤ) : ℚ_[l]) ≠ 0 := by exact_mod_cast hn
    rw [Padic.norm_eq_zpow_neg_valuation hq, Padic.valuation_intCast, _root_.zpow_neg, _root_.zpow_natCast,
      le_mul_inv_iff₀ (by have := (Fact.out : l.Prime).pos; positivity), one_mul]
    have := Int.le_of_dvd (abs_pos.2 hn) ((dvd_abs _ _).2 (padicValInt_dvd (p := l) n))
    exact_mod_cast this
  have hp : 0 < ‖((n : ℤ) : ℚ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast hn)
  have := Real.log_nonneg h1
  rw [Real.log_mul (abs_ne_zero.2 (by exact_mod_cast hn)) hp.ne'] at this
  rw [e]
  linarith
private theorem totDisc_quot {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    TotallyDisconnectedSpace (G ⧸ N) := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  by_contra hx
  have hx' : x ∉ N := fun h => hx ((QuotientGroup.eq_one_iff x).2 h)
  have ho : IsOpen {g : G | g * x ∉ N} := hN.isOpen_compl.preimage (continuous_mul_const x)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho (by simpa using hx')
  let V : Subgroup (G ⧸ N) := U.toSubgroup.map (QuotientGroup.mk' N)
  have hVo : IsOpen (V : Set (G ⧸ N)) := QuotientGroup.isOpenMap_coe _ U.isOpen'
  have hV : IsClopen (V : Set (G ⧸ N)) := ⟨V.isClosed_of_isOpen hVo, hVo⟩
  obtain ⟨u, hu, hux⟩ := hV.connectedComponent_subset V.one_mem hy
  exact hU (U.toSubgroup.inv_mem hu) (QuotientGroup.eq.1 hux)
section Host
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N]
  {e : ℕ} {ψ : DirichletCharacter c.O N} {o₁ : ℕ} {S : Finset Pl} {A : S → ValuationSubring Ω}
  {F : Frame c.O (Formalism.ConjugateSelfDual.G ℚ Ω) (Gam Ω S) S}
private theorem algClosure (K Ω : Type) [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Algebra K Ω]
    [IsScalarTower ℚ K Ω] : IsAlgClosure K Ω :=
  haveI : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic
  ⟨IsAlgClosure.isAlgClosed ℚ, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
private theorem cont_pt (hd : HostData l e ψ o₁) (hF : IsHostFrame Ω c e ψ S A F) {g₁ : Gam Ω S} (hg : F.Marked g₁)
    {r : Gam Ω S →* GG 3 (PadicAlgCl l)} (hr : F.IsCharZeroPt g₁ r) : Continuous (mats r) := by
  haveI : IsGalois ℚ Ω := IsAlgClosure.isGalois ℚ Ω
  haveI hcl := isClosed_NS Ω (S : Set Pl)
  haveI : CompactSpace (Gam Ω S) := inferInstance
  haveI : TotallyDisconnectedSpace (Gam Ω S) := totDisc_quot _ hcl
  exact (isCharZeroPt_basic F (hostFrame_ok Ω c e ψ o₁ hd S A F hF) g₁ hg r hr).2.2.1
private theorem trace_rz (hF : IsHostFrame Ω c e ψ S A F) (ι : Qbar l ≃+* ℂ) {σ : Formalism.ConjugateSelfDual.G ℚ Ω} {q : ℕ}
    (hσ : ((cycZ ℚ Ω l σ : ℤ_[l]ˣ) : ℤ_[l]) = q) :
    (F.rz (PadicAlgCl l) (toGS Ω _ σ⁻¹)).mat.trace =
      ι.symm (UpperTheory.V.Af.eis3 q e (ι (((UpperTheory.V.Chr.dirG ℚ Ω ψ σ⁻¹ : c.Oˣ) : c.O) : PadicAlgCl l))) := by
  let f : c.Oˣ →* (PadicAlgCl l)ˣ := Units.map (algebraMap c.O (PadicAlgCl l)).toMonoidHom
  have h1 : F.Ψ (toGS Ω _ σ⁻¹) = (UpperTheory.V.Base.chiO ℚ Ω l c.O σ ^ e)⁻¹ * UpperTheory.V.Chr.dirG ℚ Ω ψ σ⁻¹ := by
    have := DFunLike.congr_fun hF.Ψ σ⁻¹
    rw [MonoidHom.comp_apply, hF.π] at this
    rw [this, UpperTheory.V.Chr.Psi, MonoidHom.mul_apply, _root_.zpow_natCast, MonoidHom.pow_apply, map_inv, inv_pow]
  have h2 : ((f (UpperTheory.V.Base.chiO ℚ Ω l c.O σ) : (PadicAlgCl l)ˣ) : PadicAlgCl l) = q := by
    show algebraMap c.O (PadicAlgCl l) (algebraMap ℤ_[l] c.O ((cycZ ℚ Ω l σ : ℤ_[l]ˣ) : ℤ_[l])) = q
    rw [hσ, map_natCast, map_natCast]
  have h3 : ∀ t : c.Oˣ, ((tor c.O t : Matrix (Fin 3) (Fin 3) c.O).map (algebraMap c.O (PadicAlgCl l))).trace =
      (f t : PadicAlgCl l) + 1 + (f t : PadicAlgCl l)⁻¹ := fun t => by
    rw [← Units.val_inv_eq_inv_val, ← map_inv]
    simp [tor_val, Matrix.trace_fin_three, wt1, f]
  refine (h3 (F.Ψ (toGS Ω _ σ⁻¹))).trans ?_
  rw [h1, map_mul, map_inv, map_pow, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, h2,
    UpperTheory.V.Af.eis3]
  simp only [map_add, map_mul, map_inv₀, map_pow, map_natCast, map_one, RingEquiv.symm_apply_apply, _root_.mul_inv_rev, inv_inv]
  rw [mul_comm (_ ⁻¹) ((q : PadicAlgCl l) ^ e)]
  rfl
variable {K : Type} [Field K] [NumberField K] [IsCMField K] [Algebra K Ω] [IsScalarTower ℚ K Ω]
omit [IsCMField K] in
private theorem ker_lift (hK : IsQi K) (hF : IsHostFrame Ω c e ψ S A F) {g : Gam Ω S} (hg : g ∈ F.η.ker) :
    ∃ s : Formalism.ConjugateSelfDual.G K Ω, toGS Ω _ (s.restrictScalars ℚ) = g := by
  obtain ⟨σ, rfl⟩ : ∃ σ, toGS Ω (S : Set Pl) σ = g := QuotientGroup.mk_surjective g
  have h : σ ∈ (eta4 Ω).ker := by
    rw [← hF.η, hF.π]
    exact hg
  rw [← (gaussian_field_range_eq_ker_quartic_char.2 Ω K hK).1] at h
  obtain ⟨s, rfl⟩ := h
  exact ⟨s, rfl⟩
private theorem adm3 (hK : IsQi K) (hd : HostData l e ψ o₁) (hF : IsHostFrame Ω c e ψ S A F) {ι : Qbar l ≃+* ℂ}
    {g₁ : Gam Ω S} (hg : F.Marked g₁) {r : Gam Ω S →* GG 3 (PadicAlgCl l)} (hr : F.IsCharZeroPt g₁ r) (hI : TypeI F.η r)
    {ρ : Formalism.ConjugateSelfDual.G K Ω →* GL (Fin 3) (Qbar l)}
    (hρ : ∀ s : Formalism.ConjugateSelfDual.G K Ω, (ρ s : Matrix (Fin 3) (Fin 3) (Qbar l)) = (r (toGS Ω _ (s.restrictScalars ℚ))).mat)
    (ha : UpperTheory.V.Af.IsAutCsd ι (UpperTheory.V.Af.tw ρ (cycBar K Ω l ^ (-1 : ℤ)))) : UpperTheory.V.Af.Adm3 ι e N ρ := by
  haveI := algClosure K Ω
  haveI : IsGalois K Ω := IsAlgClosure.isGalois K Ω
  refine ⟨⟨top_ne_bot, fun _ _ _ => trivial, fun W _ hW => hI W fun g hg v hv => ?_⟩, by rwa [_root_.zpow_neg_one] at ha,
    ?_, levelAway_of_pt Ω c e ψ o₁ hd S A F hF K hK g₁ hg r hr ρ hρ,
    levelAt_of_pt Ω c e ψ o₁ hd S A F hF K hK g₁ hg r hr ρ hρ⟩
  · obtain ⟨s, rfl⟩ := ker_lift hK hF hg
    have := hW s v hv
    rwa [hρ] at this
  · have h1 : Continuous fun s => (ρ s : Matrix (Fin 3) (Fin 3) (Qbar l)) := by
      rw [funext hρ]
      exact (cont_pt hd hF hg hr).comp ((continuous_quotient_mk' : Continuous (toGS Ω (S : Set Pl))).comp
        (UpperTheory.V.Base.galEmbTop ℚ K Ω).1.continuous)
    refine Units.continuous_iff.2 ⟨h1, ?_⟩
    simp only [← map_inv]
    exact h1.comp continuous_inv
omit [IsCMField K] in
private theorem exists_w {p : ℕ} (hp : p.Prime) {B : ValuationSubring Ω} (hB : B.valuation (p : Ω) < 1) :
    ∃ w : HeightOneSpectrum (𝓞 K), IsPlaceOver B w ∧ (p : 𝓞 K) ∈ w.asIdeal := by
  haveI := algClosure K Ω
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h1, h2, h3, -⟩ := UpperTheory.V.Base.places K Ω p B
  obtain ⟨w, hw⟩ := h1 fun h => (h2 h).2 hB
  exact ⟨w, hw, (h3 w hw).1 hB⟩
private theorem key (hK : IsQi K) {a b : ℕ} (hN : NB K a b) (hd : HostData l e ψ o₁) (hF : IsHostFrame Ω c e ψ S A F)
    (ι : Qbar l ≃+* ℂ) {g₁ : Gam Ω S} (hg : F.Marked g₁) {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) (h7 : 7 ≤ p)
    (hpl : ¬ p ∣ l * N) {B : ValuationSubring Ω} (hB : B.valuation (p : Ω) < 1) {σ : Formalism.ConjugateSelfDual.G ℚ Ω}
    (hσ : σ ∈ (eta4 Ω).ker) (hfr : IsFrob B (p ^ 2) σ) {I : Type} (s : Finset I)
    (r : I → (Gam Ω S →* GG 3 (PadicAlgCl l))) (hr : ∀ i ∈ s, F.IsCharZeroPt g₁ (r i) ∧ TypeI F.η (r i))
    (ha : ∀ i ∈ s, ∃ ρ : Formalism.ConjugateSelfDual.G K Ω →* GL (Fin 3) (Qbar l),
      (∀ t : Formalism.ConjugateSelfDual.G K Ω, (ρ t : Matrix (Fin 3) (Fin 3) (Qbar l)) = (r i (toGS Ω _ (t.restrictScalars ℚ))).mat) ∧
      UpperTheory.V.Af.IsAutCsd ι (UpperTheory.V.Af.tw ρ (cycBar K Ω l ^ (-1 : ℤ))))
    (hi : ∀ i ∈ s, ∀ i' ∈ s, MatIso F.η.ker (mats (r i)) (mats (r i')) → i = i') :
    (∀ i ∈ s, (r i (toGS Ω _ σ⁻¹)).mat.trace ≠ (F.rz (PadicAlgCl l) (toGS Ω _ σ⁻¹)).mat.trace) ∧
    ∑ i ∈ s, -Real.log ‖(r i (toGS Ω _ σ⁻¹)).mat.trace - (F.rz (PadicAlgCl l) (toGS Ω _ σ⁻¹)).mat.trace‖ ≤
      a * N.totient * ((N : ℝ) * (e + 1)) ^ b * Real.log p := by
  classical
  haveI := algClosure K Ω
  obtain ⟨w, hw, hpw⟩ := exists_w (K := K) hp hB
  have hq := normV_inert hK hp h4 w hpw
  obtain ⟨hker, hdisc⟩ := gaussian_field_range_eq_ker_quartic_char.2 Ω K hK
  rw [← hker] at hσ
  obtain ⟨τ, rfl⟩ := hσ
  have hτ : IsFrob B (normV w) τ := by
    rw [hq]
    exact (isFrob_res B _ τ).1 hfr
  have hlp : l ≠ p := by
    rintro rfl
    exact hpl (dvd_mul_right _ _)
  have hlw : (l : 𝓞 K) ∉ w.asIdeal := fun h => by
    have hc : IsCoprime (l : 𝓞 K) (p : 𝓞 K) := Nat.Coprime.cast ((Nat.coprime_primes Fact.out hp).2 hlp)
    obtain ⟨x, y, hxy⟩ := hc
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (hxy ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h) (w.asIdeal.mul_mem_left _ hpw)))
  have htr := trace_rz hF ι (σ := UpperTheory.V.Base.galEmb ℚ K Ω τ) (cycZ_of_isFrob hlw hw hτ)
  haveI : NeZero N.totient := ⟨(Nat.totient_pos.2 (NeZero.pos N)).ne'⟩
  set z₀ := ι (((UpperTheory.V.Chr.dirG ℚ Ω ψ (UpperTheory.V.Base.galEmb ℚ K Ω τ)⁻¹ : c.Oˣ) : c.O) : PadicAlgCl l) with hz₀
  have hz : z₀ ^ N.totient = 1 := by
    rw [hz₀, ← map_pow, ← SubmonoidClass.coe_pow, ← Units.val_pow_eq_pow_val, UpperTheory.V.Chr.dirG, MonoidHom.comp_apply,
      ← map_pow, ZMod.pow_totient]
    simp
  letI : Fintype (rootsOfUnity N.totient ℂ) := Fintype.ofFinite _
  obtain ⟨NN, hN0, hle, H⟩ := hN e hd.e_pos N (NeZero.pos N) p w hp hpw h7 (fun h => hpl (h.mul_left _))
    (by
      rw [hdisc, dvd_neg]
      intro h
      have := Int.le_of_dvd (by norm_num) h
      omega)
    (rootsOfUnity N.totient ℂ) (fun o => ((o : ℂˣ) : ℂ))
    (fun o => ⟨N.totient, NeZero.pos _, (mem_rootsOfUnity' _ _).1 o.2⟩)
    (fun u => ⟨(u.restrictRootsOfUnity N.totient).toEquiv, fun o => by simp⟩)
  rw [← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity] at hle
  choose! ρ hρ haut using ha
  let o₀ : rootsOfUnity N.totient ℂ := rootsOfUnity.mkOfPowEq z₀ hz
  have hiso : ∀ i ∈ s, ∀ i' ∈ s, UpperTheory.V.Af.RepIso (ρ i) (ρ i') → i = i' := by
    rintro i his i' his' ⟨M, hM⟩
    refine hi i his i' his' ⟨M, fun g hg => ?_⟩
    obtain ⟨t, rfl⟩ := ker_lift hK hF hg
    rw [mats, mats, ← hρ i his, ← hρ i' his', hM, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
  have hmem : ∀ o, ∀ x ∈ (if o = o₀ then s.image ρ else ∅), ∃ i ∈ s, ρ i = x := fun o x hx => by
    split_ifs at hx
    · exact Finset.mem_image.1 hx
    · simp at hx
  obtain ⟨H1, H2⟩ := H l hd.l_odd hlp Ω ι B hw τ hτ (fun o => if o = o₀ then s.image ρ else ∅)
    (fun o x hx => by
      obtain ⟨i, his, rfl⟩ := hmem o x hx
      exact Or.inl (adm3 hK hd hF hg (hr i his).1 (hr i his).2 (hρ i his) (haut i his)))
    (fun o x hx x' hx' h => by
      obtain ⟨i, his, rfl⟩ := hmem o x hx
      obtain ⟨i', his', rfl⟩ := hmem o x' hx'
      rw [hiso i his i' his' h])
  have hρτ : ∀ i ∈ s, (ρ i τ⁻¹ : Matrix (Fin 3) (Fin 3) (Qbar l)) =
      (r i (toGS Ω _ (UpperTheory.V.Base.galEmb ℚ K Ω τ)⁻¹)).mat := fun i his => hρ i his _
  have hne : ∀ i ∈ s, (r i (toGS Ω _ (UpperTheory.V.Base.galEmb ℚ K Ω τ)⁻¹)).mat.trace ≠
      (F.rz (PadicAlgCl l) (toGS Ω _ (UpperTheory.V.Base.galEmb ℚ K Ω τ)⁻¹)).mat.trace := fun i his => by
    rw [htr, ← hρτ i his]
    exact H1 o₀ (ρ i) (by rw [if_pos rfl]; exact Finset.mem_image_of_mem _ his)
  refine ⟨hne, le_trans ?_ ((log_le_of_norm (l := l) hN0).trans hle)⟩
  rw [Finset.prod_eq_single o₀ (fun o _ ho => by rw [if_neg ho, Finset.prod_empty]) (by simp), if_pos rfl,
    Finset.prod_image fun i his i' his' h => hiso i his i' his' ⟨1, fun t => by simp [h]⟩,
    Finset.prod_congr rfl fun i his => by rw [hρτ i his]] at H2
  rw [Finset.sum_neg_distrib, neg_le_neg_iff, ← Real.log_prod fun i his => norm_ne_zero_iff.2 (sub_ne_zero.2 (hne i his)),
    htr]
  exact Real.log_le_log (norm_pos_iff.2 (by exact_mod_cast hN0)) H2
end Host
private theorem final_bound (a b l N e p : ℕ) (hl : 3 ≤ l) (hN : 2 ≤ N) (he : 1 ≤ e) (hp : p ≤ 12 * (l * N)) :
    2 * (a * N.totient * ((N : ℝ) * (e + 1)) ^ b * Real.log p) ≤ ((l : ℝ) * N * e) ^ (2 * a + 1 + b + 3) := by
  have hlN : 6 ≤ l * N := Nat.mul_le_mul hl hN
  have hx : l * N ≤ l * N * e := Nat.le_mul_of_pos_right _ he
  have h1 : 2 * a ≤ (l * N * e) ^ (2 * a) := (Nat.lt_pow_self (by omega)).le
  have h2 : N.totient ≤ l * N * e := (Nat.totient_le N).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hx)
  have h3 : N * (e + 1) ≤ l * N * e := by
    have : N * (e + 1) ≤ N * (l * e) := Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith
  have h4 : p ≤ (l * N * e) ^ 3 := by
    generalize l * N * e = x at hx ⊢
    have : 6 * 6 ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have h5 : 2 * a * N.totient * (N * (e + 1)) ^ b * p ≤ (l * N * e) ^ (2 * a + 1 + b + 3) := by
    rw [pow_add, pow_add, pow_succ]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.pow_le_pow_left h3 _)) h4
  have h6 : ((2 * a * N.totient * (N * (e + 1)) ^ b * p : ℕ) : ℝ) ≤ (((l * N * e) ^ (2 * a + 1 + b + 3) : ℕ) : ℝ) :=
    Nat.cast_le.2 h5
  push_cast at h6
  refine le_trans ?_ h6
  have h7 : Real.log p ≤ p := Real.log_le_self (Nat.cast_nonneg _)
  calc _ = (2 * a * N.totient * ((N : ℝ) * (e + 1)) ^ b) * Real.log p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
end

set_option autoImplicit false
open NumberField Matrix IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Aut UpperTheory.V.UnitaryThreeInertia
open IsDedekindDomain
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution :
    Af.CongruenceNumberRankThree → HostNumber := by
  intro hNum K _ _ _ hK
  obtain ⟨a, b, hN⟩ := hNum K hK.1
  refine ⟨2 * a + 1 + b + 3, fun Ω _ _ _ l hl c N _ e ψ o₁ hd S A F hF ι g₁ hg => ?_⟩
  classical
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨p, hp, h4, h7, hpl, hple⟩ := exists_p (l * N) (Nat.mul_pos hl.out.pos (NeZero.pos N))
  obtain ⟨B, hB⟩ := (UpperTheory.V.Chr.placesQ Ω).1 p hp
  obtain ⟨σ, hσ, hfr⟩ : ∃ σ : Formalism.ConjugateSelfDual.G ℚ Ω, σ ∈ (eta4 Ω).ker ∧ IsFrob B (p ^ 2) σ := by
    letI : Algebra K Ω := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom.toAlgebra
    haveI : IsScalarTower ℚ K Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    haveI := algClosure K Ω
    obtain ⟨w, hw, hpw⟩ := exists_w (K := K) hp hB
    obtain ⟨τ, hτ⟩ := exists_isFrob hw
    rw [normV_inert hK hp h4 w hpw] at hτ
    exact ⟨τ.restrictScalars ℚ, (gaussian_field_range_eq_ker_quartic_char.2 Ω K hK).1 ▸ ⟨τ, rfl⟩, (isFrob_res B _ τ).2 hτ⟩
  refine ⟨toGS Ω _ σ⁻¹, fun r hr hI hb => ?_, fun n r hr hi => ?_⟩
  · obtain ⟨inst, tw, hρ⟩ := hb.aut
    exact (key hK hN hd hF ι hg hp h4 h7 hpl hB hσ hfr (Finset.univ : Finset Unit) (fun _ => r) (fun _ _ => ⟨hr, hI⟩)
      (fun _ _ => hρ) (fun _ _ _ _ _ => rfl)).1 () (Finset.mem_univ _)
  · choose inst tw hρ using fun i => (hr i).2.2.aut
    have hlog : Real.log l ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast hl.out.pos)
      (by exact_mod_cast hl.out.ne_one)
    let j : Fin n → (K →+* Ω) := fun i => @algebraMap K Ω _ _ (inst i)
    have hcard : Fintype.card (K →+* Ω) = 2 := (NumberField.Embeddings.card K Ω).trans hK.1
    rw [Finset.sum_mul]
    simp only [vl1, div_mul_cancel₀ _ hlog]
    rw [← Finset.sum_fiberwise Finset.univ j]
    refine le_trans (Finset.sum_le_card_nsmul _ _ (a * N.totient * ((N : ℝ) * (e + 1)) ^ b * Real.log p) fun f _ => ?_) ?_
    · letI : Algebra K Ω := f.toAlgebra
      haveI : IsScalarTower ℚ K Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
      refine (key hK hN hd hF ι hg hp h4 h7 hpl hB hσ hfr _ r (fun i _ => ⟨(hr i).1, (hr i).2.1⟩) (fun i hi => ?_)
        (fun i _ i' _ => hi i i')).2
      have e1 : inst i = f.toAlgebra := Algebra.algebra_ext _ _ fun x => DFunLike.congr_fun (Finset.mem_filter.1 hi).2 x
      have h1 := hρ i
      revert h1
      generalize tw i = t
      revert t
      rw [e1]
      exact fun _ h => h
    · rw [Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
      have h2 := hl.out.two_le
      have h3 := hd.l_odd
      obtain ⟨k, hk⟩ := hd.N_even
      have h5 := NeZero.pos N
      exact final_bound a b l N e p (by omega) (by omega) hd.e_pos hple
end UpperTheory.V.UnitaryThreeInertia
