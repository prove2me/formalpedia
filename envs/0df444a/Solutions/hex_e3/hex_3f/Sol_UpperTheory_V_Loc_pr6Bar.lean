-- Prove2me | solution 1 for UpperTheory.V.Loc.pr6Bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:15:34.857591+00:00
-- url     : https://prove2.me/submissions/e387209d-e155-40a0-9da1-9ccc6b5a1959

import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_47.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaSpec
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_c9.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HeckeLAdicParameterAbove_3b4df0594ed887d0
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_0f.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CrystallineTransferSurjection
import Definitions.hex_bc.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fCoef
import Definitions.hex_16.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fDescAvg
import Definitions.hex_21.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycInertia
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_7a.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DualInclUnit
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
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
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_8b.hex_97.Thm_GlobalTheory_CompactRepField_exists_countable_family
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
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
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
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
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range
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
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_Coh_InflationTransgression_cj_coe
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
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_f0.hex_dd.Thm_UpperTheory_V_Loc_cycInertia
import Theorems.hex_56.hex_69.Thm_UpperTheory_V_Loc_pr6
import Theorems.hex_e2.hex_a7.Thm_UpperTheory_V_Loc_z1fCoef
import Theorems.hex_cc.hex_be.Thm_UpperTheory_V_Loc_z1fDesc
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
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.Coh.InflationTransgression.cj_coe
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published UpperTheory.V.W
namespace UpperTheory.V.Loc.DualInclusionBarsotti
section SlopeTestRemainingChoices
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
private theorem dualIncl_fst (K : IntermediateField F E) (x : DualNumber ↥K) :
    (dualIncl K x).fst = ((x.fst : ↥K) : E) := by simp [dualIncl]
private theorem dualIncl_snd (K : IntermediateField F E) (x : DualNumber ↥K) :
    (dualIncl K x).snd = ((x.snd : ↥K) : E) := by simp [dualIncl]
private theorem dualIncl_inj (K : IntermediateField F E) : Function.Injective (dualIncl K) := by
  intro x y h
  have h1 := congrArg TrivSqZeroExt.fst h
  have h2 := congrArg TrivSqZeroExt.snd h
  rw [dualIncl_fst, dualIncl_fst] at h1
  rw [dualIncl_snd, dualIncl_snd] at h2
  exact TrivSqZeroExt.ext (Subtype.ext h1) (Subtype.ext h2)
private theorem dualIncl_unit (K : IntermediateField F E) (x : DualNumber ↥K) (h1 : IsUnit (dualIncl K x)) :
    IsUnit x := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, dualIncl_fst, isUnit_iff_ne_zero] at h1
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
  intro h0
  exact h1 (by rw [h0]; rfl)
private theorem gl_range_iff (K : IntermediateField F E) (u : GL (Fin n) (DualNumber E)) :
    u ∈ (Matrix.GeneralLinearGroup.map (n := Fin n) (dualIncl K)).range ↔
    ∀ a b, ((u : Matrix (Fin n) (Fin n) (DualNumber E)) a b).fst ∈ K ∧
      ((u : Matrix (Fin n) (Fin n) (DualNumber E)) a b).snd ∈ K := by
  constructor
  · rintro ⟨v, rfl⟩ a b
    change (dualIncl K (v a b)).fst ∈ K ∧ (dualIncl K (v a b)).snd ∈ K
    rw [dualIncl_fst, dualIncl_snd]
    exact ⟨SetLike.coe_mem _, SetLike.coe_mem _⟩
  intro hu
  let A : Matrix (Fin n) (Fin n) (DualNumber ↥K) := Matrix.of fun a b =>
    TrivSqZeroExt.inl (⟨_, (hu a b).1⟩ : ↥K) + TrivSqZeroExt.inr (⟨_, (hu a b).2⟩ : ↥K)
  have hA : A.map (dualIncl K) = (u : Matrix (Fin n) (Fin n) (DualNumber E)) := by
    refine Matrix.ext fun a b => ?_
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [Matrix.map_apply, dualIncl_fst]; simp [A]
    · rw [Matrix.map_apply, dualIncl_snd]; simp [A]
  have hd : IsUnit A.det := by
    refine dualIncl_unit K _ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA]
    exact (Matrix.isUnit_iff_isUnit_det _).1 u.isUnit
  exact ⟨((Matrix.isUnit_iff_isUnit_det _).2 hd).unit, Units.ext hA⟩
private theorem ents_finite (A : Matrix (Fin n) (Fin n) (DualNumber E)) : (ents A).Finite :=
  (Set.finite_range _).union (Set.finite_range _)
private theorem of_ents {A : Matrix (Fin n) (Fin n) (DualNumber E)} {K : IntermediateField F E}
    (h : ents A ⊆ K) (a b : Fin n) : (A a b).fst ∈ K ∧ (A a b).snd ∈ K :=
  ⟨h (Or.inl ⟨(a, b), rfl⟩), h (Or.inr ⟨(a, b), rfl⟩)⟩
end SlopeTestRemainingChoices
private theorem desc {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] {n : ℕ} (r' : Γ →* GL (Fin n) (DualNumber (PadicAlgCl l)))
    (h : GL (Fin n) (DualNumber (PadicAlgCl l)))
    (hc1 : ∀ a b, Continuous fun g => ((r' g : Matrix (Fin n) (Fin n) (DualNumber (PadicAlgCl l))) a b).fst)
    (hc2 : ∀ a b, Continuous fun g => ((r' g : Matrix (Fin n) (Fin n) (DualNumber (PadicAlgCl l))) a b).snd) :
    ∃ (L : IntermediateField ℚ_[l] (PadicAlgCl l)) (_ : FiniteDimensional ℚ_[l] L)
      (r₁ : Γ →* GL (Fin n) (DualNumber ↥L)) (h₁ : GL (Fin n) (DualNumber ↥L)),
      (∀ g, Matrix.GeneralLinearGroup.map (dualIncl L) (r₁ g) = r' g) ∧
        Matrix.GeneralLinearGroup.map (dualIncl L) h₁ = h := by
  obtain ⟨ι, _, K, hK, hcov⟩ := GlobalTheory.CompactRepField.exists_countable_family l
  let S : IntermediateField ℚ_[l] (PadicAlgCl l) → Subgroup Γ := fun M =>
    (Matrix.GeneralLinearGroup.map (n := Fin n) (dualIncl M)).range.comap r'
  have hS : ∀ M g, g ∈ S M ↔ ∀ a b, ((r' g : Matrix (Fin n) (Fin n) (DualNumber (PadicAlgCl l))) a b).fst ∈ M ∧
      ((r' g : Matrix (Fin n) (Fin n) (DualNumber (PadicAlgCl l))) a b).snd ∈ M :=
    fun M g => gl_range_iff M (r' g)
  have hKcl : ∀ m, IsClosed (K m : Set (PadicAlgCl l)) := fun m =>
    haveI : FiniteDimensional ℚ_[l] (K m).toSubalgebra.toSubmodule := hK m
    Submodule.closed_of_finiteDimensional (K m).toSubalgebra.toSubmodule
  have hcl : ∀ m, IsClosed (S (K m) : Set Γ) := fun m => by
    have : (S (K m) : Set Γ) = ⋂ a, ⋂ b,
        ((fun g => ((r' g : Matrix (Fin n) (Fin n) (DualNumber (PadicAlgCl l))) a b).fst) ⁻¹' (K m) ∩
          (fun g => ((r' g : Matrix (Fin n) (Fin n) (DualNumber (PadicAlgCl l))) a b).snd) ⁻¹' (K m)) := by
      ext g
      simp only [Set.mem_iInter]
      exact hS _ g
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      ((hKcl m).preimage (hc1 a b)).inter ((hKcl m).preimage (hc2 a b))
  have hun : ⋃ m, (S (K m) : Set Γ) = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨m, hm⟩ := hcov _ (ents_finite (r' g : Matrix (Fin n) (Fin n) (DualNumber (PadicAlgCl l))))
    exact Set.mem_iUnion.2 ⟨m, (hS _ g).2 (of_ents hm)⟩
  obtain ⟨m, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hcl hun
  have hop : IsOpen (S (K m) : Set Γ) :=
    Subgroup.isOpen_of_mem_nhds _ (mem_interior_iff_mem_nhds.1 hx)
  haveI : Finite (Γ ⧸ S (K m)) := Subgroup.quotient_finite_of_isOpen _ hop
  obtain ⟨m', hn⟩ := hcov (ents (h : Matrix (Fin n) (Fin n) (DualNumber (PadicAlgCl l))) ∪
      ⋃ q : Γ ⧸ S (K m), ents (r' q.out : Matrix (Fin n) (Fin n) (DualNumber (PadicAlgCl l))))
    ((ents_finite _).union (Set.finite_iUnion fun q => ents_finite _))
  haveI := hK m
  haveI := hK m'
  have hmono : ∀ M M', M ≤ M' → S M ≤ S M' := fun M M' hM g hg =>
    (hS _ g).2 fun a b => ⟨hM ((hS _ g).1 hg a b).1, hM ((hS _ g).1 hg a b).2⟩
  have hall : ∀ g, g ∈ S (K m' ⊔ K m) := fun g => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (S (K m)) g
    have hg : g = (g : Γ ⧸ S (K m)).out * (k : Γ)⁻¹ := by
      rw [hk, mul_inv_cancel_right]
    rw [hg]
    refine mul_mem (hmono _ _ le_sup_left ?_) (hmono _ _ le_sup_right (inv_mem k.2))
    exact (hS _ _).2 (of_ents fun z hz => hn (Or.inr (Set.mem_iUnion.2 ⟨_, hz⟩)))
  obtain ⟨h₁, hh₁⟩ := (gl_range_iff (K m' ⊔ K m) h).2
    (of_ents fun z hz => (le_sup_left : K m' ≤ K m' ⊔ K m) (hn (Or.inl hz)))
  have hall' : ∀ g, ∃ y, Matrix.GeneralLinearGroup.map (n := Fin n) (dualIncl (K m' ⊔ K m)) y = r' g := hall
  choose u hu using hall'
  have hinj : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin n) (dualIncl (K m' ⊔ K m))) :=
    fun x y e => Units.ext (Matrix.map_injective (dualIncl_inj _) (congrArg Units.val e))
  exact ⟨K m' ⊔ K m, inferInstance,
    MonoidHom.mk' u fun g g' => hinj (by rw [map_mul, hu, hu, hu, map_mul]), h₁, hu, hh₁⟩
private theorem fin (P : LocalPublishedTheorems) {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (φ : G →* GQ l) (hφ : Topology.IsOpenEmbedding φ) {E : Type} [Field E]
    [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] [IsTopologicalRing E] {n : ℕ} (r : G →* GL (Fin n) E)
    (hr : Continuous (fun g => (r g : Matrix (Fin n) (Fin n) E))) (y : G → Matrix (Fin n) (Fin n) E)
    (hy : y ∈ Z1 (adGL r)) (r' : G →* GL (Fin n) (DualNumber E))
    (hr' : ∀ g i j, (r' g : Matrix (Fin n) (Fin n) (DualNumber E)) i j =
      ⟨(r g : Matrix (Fin n) (Fin n) E) i j, (y g * (r g : Matrix (Fin n) (Fin n) E)) i j⟩)
    (h : GL (Fin n) (DualNumber E)) (κ : Fin n → G →* (DualNumber E)ˣ) (w : Fin n → ℤ)
    (hU : UpperTri (conjGL h r') κ) (hw : StrictAnti w) (U : Subgroup G) (hUo : IsOpen (U : Set G))
    (hκ : ∀ i, ∀ g ∈ U, φ g ∈ Iq l → κ i g = cycA l l (DualNumber E) (φ g) ^ w i)
    (hne : ∀ i j, i < j → ∃ g ∈ U, (κ i g : DualNumber E).fst ≠ (κ j g : DualNumber E).fst * (cycA l l E (φ g) : E)) :
    y ∈ finiteCocycles φ (adGL r) := by
  haveI : IsModuleTopology ℚ_[l] (Matrix (Fin n) (Fin n) E) :=
    inferInstanceAs (IsModuleTopology ℚ_[l] (Fin n → Fin n → E))
  haveI : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hUo
  haveI : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have cM : ContAction (adGL (r.comp U.subtype)) := by
    have hr1 : Continuous (fun g : U => (r g : Matrix (Fin n) (Fin n) E)) := hr.comp continuous_subtype_val
    have hi : Continuous (fun g : U => (((r g)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) := by
      simp only [← map_inv]
      exact hr.comp (continuous_inv.comp continuous_subtype_val)
    exact ((hr1.comp continuous_fst).matrix_mul continuous_snd).matrix_mul (hi.comp continuous_fst)
  let j : (⊤ : Subgroup U) →* G := U.subtype.comp (⊤ : Subgroup U).subtype
  obtain ⟨-, -, -, x, hx⟩ := pr6 P (φ.comp U.subtype) (hφ.comp hUo.isOpenEmbedding_subtypeVal)
    (adGL (r.comp U.subtype)) cM (fun g => y g)
    ⟨hy.1.comp continuous_subtype_val, fun g k => hy.2 g k⟩ ⊤ (by simp) (r.comp j)
    (hr.comp (continuous_subtype_val.comp continuous_subtype_val)) LinearMap.id LinearMap.id (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (r'.comp j) (fun g => hr' (j g)) h (fun i => (κ i).comp j) w
    (fun g => hU (j g)) hw (fun i g hg => hκ i (j g) g.1.2 hg)
    (fun a b hab => by
      obtain ⟨g, hg, e⟩ := hne a b hab
      exact ⟨⟨⟨g, hg⟩, trivial⟩, e⟩)
  refine (z1fDesc φ (adGL r) U.normalCore y hy).2
    ⟨⟨hy.1.comp continuous_subtype_val, fun g k => hy.2 g k⟩, x, fun g => ?_⟩
  exact hx ⟨g, U.normalCore_le g.2⟩
end UpperTheory.V.Loc.DualInclusionBarsotti
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published UpperTheory.V.W
set_option maxHeartbeats 800000
open UpperTheory.V.Loc UpperTheory.V.Loc.DualInclusionBarsotti
namespace UpperTheory.V.Loc
theorem _root_.solution :
    UpperTheory.V.Loc.LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →* GQ l), Topology.IsOpenEmbedding φ → ∀ {n : ℕ} (r : H →* GL (Fin n) (Qbar l)), Continuous r → ∀ y ∈ Z1 (UpperTheory.V.Loc.adGL r), ∀ r' : H →* GL (Fin n) (DualNumber (Qbar l)), (∀ g i j, (r' g : Matrix (Fin n) (Fin n) (DualNumber (Qbar l))) i j = ⟨(r g : Matrix (Fin n) (Fin n) (Qbar l)) i j, (y g * (r g : Matrix (Fin n) (Fin n) (Qbar l))) i j⟩) → ∀ (κ : Fin n → H →* (DualNumber (Qbar l))ˣ) (m : Fin n → ℤ), HasFlag r' κ → StrictAnti m → ∀ U : Subgroup H, IsOpen (U : Set H) → (∀ i, ∀ g ∈ U, φ g ∈ UpperTheory.V.Loc.Iq l → ((κ i g : (DualNumber (Qbar l))ˣ) : DualNumber (Qbar l)) = algebraMap (Qbar l) (DualNumber (Qbar l)) (((UpperTheory.V.Loc.cycA l l (Qbar l) (φ g)) ^ m i : (Qbar l)ˣ) : Qbar l)) → (∀ i j, i < j → m j + 2 ≤ m i ∨ ∃ g ∈ U, (κ i g : DualNumber (Qbar l)).fst ≠ (κ j g : DualNumber (Qbar l)).fst * (UpperTheory.V.Loc.cycA l l (Qbar l) (φ g) : Qbar l)) → y ∈ UpperTheory.V.Loc.finiteCocycles φ (UpperTheory.V.Loc.adGL r) := by
  intro P l _ Γ _ _ _ φ hφ n r hr0 y hy r' hr' κ w ⟨h, hU⟩ hw U hUo hκ hgap
  have hc : IsClosed (φ.range : Set (GQ l)) := φ.range.isClosed_of_isOpen hφ.isOpen_range
  haveI : CompactSpace Γ := (Topology.IsClosedEmbedding.mk hφ.isEmbedding hc).compactSpace
  haveI : T2Space Γ := hφ.isEmbedding.t2Space
  have hr : Continuous fun g => (r g : Matrix (Fin n) (Fin n) (Qbar l)) := Units.continuous_val.comp hr0
  have hne : ∀ i j, i < j → ∃ g ∈ U, (κ i g : DualNumber (Qbar l)).fst ≠
      (κ j g : DualNumber (Qbar l)).fst * (cycA l l (Qbar l) (φ g) : Qbar l) := by
    intro i j hij
    rcases hgap i j hij with h2 | h2
    · obtain ⟨-, -, ⟨⟨g, hg, rfl⟩, hI⟩, hs⟩ := ((cycInertia l).2 (U.map φ) (hφ.isOpenMap _ hUo))
      refine ⟨g, hg, fun e => hs ?_⟩
      rw [hκ i g hg hI, hκ j g hg hI, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inl, ← Units.val_mul, Units.val_inj, ← zpow_add_one, ← mul_inv_eq_one, ← zpow_sub] at e
      have h3 : IsOfFinOrder (cycA l l (Qbar l) (φ g)) := isOfFinOrder_iff_zpow_eq_one.2 ⟨_, by omega, e⟩
      have hi : Function.Injective (Units.map (algebraMap ℤ_[l] (Qbar l) : ℤ_[l] →* Qbar l)) :=
        Units.map_injective (by
          rw [IsScalarTower.algebraMap_eq ℤ_[l] ℚ_[l] (Qbar l)]
          exact (algebraMap ℚ_[l] (Qbar l)).injective.comp Subtype.val_injective)
      exact (hi.isOfFinOrder_iff).1 h3
    · exact h2
  have hfst : ∀ g a b, ((r' g : Matrix (Fin n) (Fin n) (DualNumber (Qbar l))) a b).fst =
      (r g : Matrix (Fin n) (Fin n) (Qbar l)) a b := fun g a b => by rw [hr']; rfl
  have hsnd : ∀ g a b, ((r' g : Matrix (Fin n) (Fin n) (DualNumber (Qbar l))) a b).snd =
      (y g * (r g : Matrix (Fin n) (Fin n) (Qbar l))) a b := fun g a b => by rw [hr']; rfl
  obtain ⟨L, _, s', h₁, he, hh⟩ := desc r' h
    (fun a b => by simp only [hfst]; exact hr.matrix_elem a b)
    (fun a b => by simp only [hsnd]; exact (hy.1.matrix_mul hr).matrix_elem a b)
  haveI : IsModuleTopology ℚ_[l] ↥L := isModuleTopologyOfFiniteDimensional
  let ι : ↥L →+* PadicAlgCl l := L.val.toRingHom
  let f := dualIncl L
  have hι : Function.Injective ι := Subtype.val_injective
  have hιm : Function.Injective fun X : Matrix (Fin n) (Fin n) ↥L => X.map ι := Matrix.map_injective hι
  have hfi : Function.Injective f := dualIncl_inj L
  have hcont : ∀ z : Γ → Matrix (Fin n) (Fin n) ↥L, Continuous (fun g => (z g).map ι) → Continuous z :=
    fun z hz => continuous_matrix fun a b => Topology.IsInducing.subtypeVal.continuous_iff.2 (hz.matrix_elem a b)
  have hem : ∀ g a b, f ((s' g : Matrix (Fin n) (Fin n) (DualNumber ↥L)) a b) =
      (r' g : Matrix (Fin n) (Fin n) (DualNumber (Qbar l))) a b := fun g a b => by rw [← he]; rfl
  let s : Γ →* GL (Fin n) ↥L :=
    (Matrix.GeneralLinearGroup.map (TrivSqZeroExt.fstHom ↥L ↥L ↥L).toRingHom).comp s'
  have hsm : ∀ g, (s g : Matrix (Fin n) (Fin n) ↥L).map ι = (r g : Matrix (Fin n) (Fin n) (Qbar l)) := fun g => by
    ext a b
    rw [← hfst, ← hem, dualIncl_fst]; rfl
  let z : Γ → Matrix (Fin n) (Fin n) ↥L := fun g =>
    (s' g : Matrix (Fin n) (Fin n) (DualNumber ↥L)).map TrivSqZeroExt.snd *
      (((s g)⁻¹ : GL (Fin n) ↥L) : Matrix (Fin n) (Fin n) ↥L)
  have hzs : ∀ g, z g * (s g : Matrix (Fin n) (Fin n) ↥L) =
      (s' g : Matrix (Fin n) (Fin n) (DualNumber ↥L)).map TrivSqZeroExt.snd := fun g => by
    simp only [z, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hz : ∀ g, (z g).map ι = y g := fun g => by
    have h1 : (z g).map ι * (r g : Matrix (Fin n) (Fin n) (Qbar l)) = y g * (r g : Matrix (Fin n) (Fin n) (Qbar l)) := by
      rw [← hsm g, ← Matrix.map_mul, hzs, hsm]
      ext a b
      rw [← hsnd, ← hem, dualIncl_snd]; rfl
    exact (Units.mul_left_inj (r g)).1 h1
  have had : ∀ g X, (adGL s g X).map ι = adGL r g (X.map ι) := fun g X => by
    change ((s g : Matrix (Fin n) (Fin n) ↥L) * X * ((s g)⁻¹ : GL (Fin n) ↥L)).map ι =
      (r g : Matrix (Fin n) (Fin n) (Qbar l)) * X.map ι * ((r g)⁻¹ : GL (Fin n) (Qbar l))
    rw [← map_inv, ← map_inv, Matrix.map_mul, Matrix.map_mul, hsm, hsm]
  have hcj : ∀ g a b, f ((conjGL h₁ s' g : Matrix (Fin n) (Fin n) (DualNumber ↥L)) a b) =
      (h * r' g * h⁻¹ : GL (Fin n) (DualNumber (Qbar l))) a b := fun g a b => by
    rw [← hh, ← he, ← map_inv, ← map_mul, ← map_mul]; rfl
  have hui : Function.Injective (Units.map f.toMonoidHom) := Units.map_injective hfi
  have hex : ∀ i g, ∃ u : (DualNumber ↥L)ˣ, Units.map f.toMonoidHom u = κ i g ∧
      (conjGL h₁ s' g : Matrix (Fin n) (Fin n) (DualNumber ↥L)) i i = u := fun i g => by
    have e := (hcj g i i).trans ((hU g).2 i)
    obtain ⟨u, hu⟩ := dualIncl_unit L _ (e ▸ (κ i g).isUnit)
    exact ⟨u, Units.ext (by rw [← e, ← hu]; rfl), hu.symm⟩
  choose k hk hk' using hex
  let κ₁ : Fin n → Γ →* (DualNumber ↥L)ˣ := fun i =>
    MonoidHom.mk' (k i) fun g g' => hui (by rw [map_mul, hk, hk, hk, map_mul])
  have hkf : ∀ i g, f (κ₁ i g) = κ i g := fun i g => congrArg Units.val (hk i g)
  have key : z ∈ UpperTheory.V.Loc.finiteCocycles φ (adGL s) := by
    refine fin P φ hφ s ?_ z ⟨?_, ?_⟩ s' ?_ h₁ κ₁ w ?_ hw U hUo ?_ ?_
    · exact hcont _ (by simp only [hsm]; exact hr)
    · exact hcont _ (by simp only [hz]; exact hy.1)
    · intro g g'
      apply hιm
      simp only []
      rw [Matrix.map_add _ (map_add ι), had, hz, hz, hz, hy.2 g g']
    · intro g a b
      rw [hzs]; rfl
    · intro g
      refine ⟨fun a b hab => hfi ?_, fun i => hk' i g⟩
      rw [hcj, (hU g).1 a b hab, map_zero]
    · intro i g hg hI
      apply hui
      have e1 : Units.map f.toMonoidHom (cycA l l (DualNumber ↥L) (φ g)) =
          Units.map (algebraMap (Qbar l) (DualNumber (Qbar l))).toMonoidHom (cycA l l (Qbar l) (φ g)) := by
        apply Units.ext
        apply TrivSqZeroExt.ext
        · exact dualIncl_fst _ _
        · exact dualIncl_snd _ _
      rw [map_zpow, e1, ← map_zpow]
      exact Units.ext ((hkf i g).trans (hκ i g hg hI))
    · intro i j hij
      obtain ⟨g, hg, hne⟩ := hne i j hij
      refine ⟨g, hg, fun e => hne ?_⟩
      rw [← hkf, ← hkf, dualIncl_fst, dualIncl_fst]
      have e2 := congrArg ι e
      rw [map_mul] at e2
      exact e2
  have := z1fCoef φ (adGL s) (adGL r) (L.val.toLinearMap.mapMatrix)
    (continuous_matrix fun a b => continuous_subtype_val.comp (continuous_id.matrix_elem a b)) had z key
  have e : y = fun g => (z g).map ι := funext fun g => (hz g).symm
  rw [e]
  exact this
end UpperTheory.V.Loc
