-- Prove2me | solution 1 for UpperTheory.V.Z.Keep.crOnTri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:40:23.369454+00:00
-- url     : https://prove2.me/submissions/049b73e4-8b15-477e-9135-c9ffd64037bf

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_00.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PrF
import Definitions.hex_5f.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MatrixExtendByZeroApply
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrysOfInertia
import Definitions.hex_e3.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmBilin
import Definitions.hex_7e.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmRes
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_39.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsContinuousLadicGalRepModelFiniteExtHost
import Definitions.hex_c8.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_CrOnTri
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_83.Thm_Formalism_L2_NC_HC_At_mul
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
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
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
import Theorems.hex_c9.hex_1f.Thm_P2M_Formalism_L2_NC_HC_one___541991261b81
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
import Theorems.hex_1e.hex_d6.Thm_UpperTheory_V_Loc_admissible_of_bilinear_openSubgroup_galois
import Theorems.hex_86.hex_bd.Thm_UpperTheory_V_Loc_crExt
import Theorems.hex_59.hex_b7.Thm_UpperTheory_V_Loc_crUnr
import Theorems.hex_e1.hex_07.Thm_UpperTheory_V_Loc_isCrys_isDR_restrict_openSubgroup
import Theorems.hex_4f.hex_9b.Thm_UpperTheory_V_Loc_prF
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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


section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
namespace UpperTheory.V.Z.Keep.PotentialOfUnlocked
section Alg
variable {Γ E : Type} [Group Γ] [Field E]
private theorem mrep_apply {n : ℕ} (M : Γ →* Matrix (Fin n) (Fin n) E) (g : Γ) (x : Fin n → E) (i : Fin n) :
    mrep M g x i = ∑ j, M g i j * x j := rfl
@[simp] private theorem pad_last (n : ℕ) (x : Fin n → E) : pad n x (Fin.last n) = 0 := by simp [pad]
@[simp] private theorem pad_cast (n : ℕ) (x : Fin n → E) (j : Fin n) : pad n x j.castSucc = x j := by
  simp [pad]
private theorem cont_mrep [TopologicalSpace Γ] [TopologicalSpace E] [IsTopologicalRing E] {n : ℕ}
    (M : Γ →* Matrix (Fin n) (Fin n) E) (h : ∀ i j, Continuous fun g => M g i j) : ContAction (mrep M) := by
  refine continuous_pi fun i => ?_
  simp only [mrep_apply]
  exact continuous_finset_sum _ fun j _ =>
    ((h i j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
private theorem tri_apply {n : ℕ} (M : Γ →* Matrix (Fin n) (Fin n) E) (h : ∀ g i j, j < i → M g i j = 0)
    (g : Γ) (i : Fin n) (x : Fin n → E) (hx : ∀ j, i < j → x j = 0) :
    (∀ j, i < j → mrep M g x j = 0) ∧ mrep M g x i = M g i i * x i := by
  constructor
  · intro j hj
    rw [mrep_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge i k with hk | hk
    · rw [hx k hk, mul_zero]
    · rw [h g j k (hk.trans_lt hj), zero_mul]
  · rw [mrep_apply]
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [h g i k hk, zero_mul]
    · rw [hx k hk, mul_zero]
private theorem filt_std {n : ℕ} (ρ : Representation E Γ (Fin n → E)) (S : Set (Γ →* Eˣ))
    (ψ : Fin n → Γ →* Eˣ) (hψ : ∀ i, ψ i ∈ S)
    (hρ : ∀ g (i : Fin n) (x : Fin n → E), (∀ j, i < j → x j = 0) →
      (∀ j, i < j → ρ g x j = 0) ∧ ρ g x i = ψ i g * x i) : FiltBy ρ S := by
  classical
  let U : ℕ → Submodule E (Fin n → E) := fun i =>
    { carrier := {x | ∀ j : Fin n, i ≤ j.val → x j = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
      smul_mem' := fun c x hx j hj => by simp [hx j hj] }
  have hU : ∀ i x, x ∈ U i ↔ ∀ j : Fin n, i ≤ j.val → x j = 0 := fun _ _ => Iff.rfl
  refine ⟨n, U, ?_, ?_, fun i hi => ⟨fun x hx j hj => hx j (Nat.le_of_succ_le hj), ψ ⟨i, hi⟩, hψ _,
    Pi.single ⟨i, hi⟩ 1, ?_, fun g => ?_⟩⟩
  · rw [eq_bot_iff]
    intro x hx
    exact funext fun j => hx j (Nat.zero_le _)
  · rw [eq_top_iff]
    intro x _ j hj
    exact absurd j.2 (not_lt.2 hj)
  · refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx j hj => hx j (Nat.le_of_succ_le hj)) ?_)
    · have e : x = (x - x ⟨i, hi⟩ • Pi.single ⟨i, hi⟩ (1 : E)) + x ⟨i, hi⟩ • Pi.single ⟨i, hi⟩ (1 : E) := by simp
      rw [e]
      refine Submodule.add_mem_sup (fun j hj => ?_) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      rcases hj.lt_or_eq with h | h
      · have hne : j ≠ ⟨i, hi⟩ := fun e => by rw [e] at h; exact lt_irrefl _ h
        simp [hx j h, Pi.single_apply, hne]
      · have e2 : j = ⟨i, hi⟩ := Fin.ext h.symm
        subst e2
        simp
    · rw [Submodule.span_singleton_le_iff_mem]
      intro j hj
      have hne : j ≠ ⟨i, hi⟩ := fun e => by rw [e] at hj; exact absurd hj (by simp)
      simp [Pi.single_apply, hne]
  · have h0 : ∀ j : Fin n, (⟨i, hi⟩ : Fin n) < j → (Pi.single ⟨i, hi⟩ (1 : E) : Fin n → E) j = 0 := fun j hj =>
      Pi.single_eq_of_ne hj.ne' _
    obtain ⟨a, b⟩ := hρ g ⟨i, hi⟩ _ h0
    intro j hj
    rcases hj.lt_or_eq with h | h
    · have hij : (⟨i, hi⟩ : Fin n) < j := h
      simp [a j hij, h0 j hij, Units.smul_def]
    · have e2 : j = ⟨i, hi⟩ := Fin.ext h.symm
      subst e2
      simp [b]
private theorem h0dual_none {V : Type} [AddCommGroup V] [Module E V] {ρ : Representation E Γ V}
    {S : Set (Γ →* Eˣ)} (h : FiltBy ρ S) (χ : Γ →* Eˣ)
    (hS : ∀ κ ∈ S, ∃ g, (κ g : E) ≠ χ g) : H0dual χ ρ = ⊥ := by
  obtain ⟨n, F, h0, hn, hF⟩ := h
  rw [eq_bot_iff]
  intro f hf
  have key : ∀ i ≤ n, F i ≤ LinearMap.ker f := by
    intro i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      obtain ⟨-, κ, hκ, x, hx, hg⟩ := hF i hi
      have h1 := ih (Nat.le_of_succ_le hi)
      rw [hx, sup_le_iff, Submodule.span_singleton_le_iff_mem]
      refine ⟨h1, ?_⟩
      obtain ⟨g, hne⟩ := hS κ hκ
      have h2 := h1 (hg g)
      rw [LinearMap.mem_ker, map_sub, map_smul, hf g x, smul_eq_mul, ← sub_mul] at h2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd (sub_eq_zero.1 h3).symm hne
      · exact h3
  have := key n le_rfl
  rw [hn, top_le_iff, LinearMap.ker_eq_top] at this
  simp [this]
end Alg
private theorem res_cont {l : ℕ} {Γ E V : Type} [Group Γ] [TopologicalSpace Γ] [CommRing E] [AddCommGroup V]
    [Module E V] [TopologicalSpace V] (H : Subgroup Γ) (π : Representation E Γ V) (hπ : ContAction π) :
    ContAction (π.comp H.subtype : Representation E H V) :=
  hπ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
private theorem key (hP : LocalPublishedTheorems) {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (φ : Γ →* GQ l) (hφ : IsOpenEmbedding φ) {E : Type} [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] [IsTopologicalRing E] (H : Subgroup Γ) [H.Normal] (hH : IsOpen (H : Set Γ)) (n : ℕ) :
    ∀ (M : Γ →* Matrix (Fin n) (Fin n) E), (∀ i j, Continuous fun g => M g i j) →
      ∀ (κ : Fin n → Γ →* Eˣ) (w : Fin n → ℤ), (∀ g i j, j < i → M g i j = 0) → (∀ g i, M g i i = κ i g) →
      StrictAnti w → (∀ i, ∀ g ∈ H, φ g ∈ Iq l → κ i g = cycA l l E (φ g) ^ w i) →
      (∀ i j, i < j → ∃ g, (κ i g : E) ≠ (κ j g : E) * (cycA l l E (φ g) : E)) → CrOn φ (mrep M) H := by
  have hφH : IsOpenEmbedding (φ.comp H.subtype) := hφ.comp hH.isOpenEmbedding_subtypeVal
  induction n with
  | zero =>
    intro M hM κ w _ _ _ _ _
    exact crUnr _ hφH _ (res_cont (l := l) H _ (cont_mrep M hM)) 0 fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro M hM κ w htri hdiag hw hI hne
    set M0 := topBlock M htri with hM0
    have hM0c : ∀ i j, Continuous fun g => M0 g i j := fun i j => hM _ _
    have htri0 : ∀ g i j, j < i → M0 g i j = 0 := fun g i j h => htri g _ _ (Fin.castSucc_lt_castSucc_iff.2 h)
    have h0 : CrOn φ (mrep M0) H := ih M0 hM0c (fun i => κ i.castSucc) (fun i => w i.castSucc) htri0
      (fun g i => hdiag g _) (fun i j h => hw (Fin.castSucc_lt_castSucc_iff.2 h)) (fun i => hI _)
      (fun i j h => hne _ _ (Fin.castSucc_lt_castSucc_iff.2 h))
    set k := κ (Fin.last n) with hk
    have hkc : Continuous fun g => (k g : E) := by
      simp only [hk, ← hdiag]; exact hM _ _
    have hkc' : Continuous fun g => ((k⁻¹ g : Eˣ) : E) := by
      have : (fun g => ((k⁻¹ g : Eˣ) : E)) = (fun g => (k g : E)) ∘ fun g => g⁻¹ := by
        ext g; simp
      rw [this]; exact hkc.comp continuous_inv
    have hch : ∀ χ : Γ →* Eˣ, Continuous (fun g => (χ g : E)) → ContAction (chRep χ) := fun χ h =>
      (h.comp continuous_fst).mul continuous_snd
    have hkcr : CrOn φ (chRep k) H :=
      crUnr _ hφH _ (res_cont (l := l) H _ (hch _ hkc)) (w (Fin.last n)) fun g hg x => by
        change (k g : E) • x = _
        rw [hk, hI _ g g.2 hg]
        rfl
    have hkcr' : CrOn φ (chRep k⁻¹) H :=
      crUnr _ hφH _ (res_cont (l := l) H _ (hch _ hkc')) (-w (Fin.last n)) fun g hg x => by
        change ((k⁻¹ g : Eˣ) : E) • x = _
        rw [MonoidHom.inv_apply, hk, hI _ g g.2 hg, zpow_neg]
        rfl
    have htw : ContAction (twist k⁻¹ (mrep M0)) :=
      (hkc'.comp continuous_fst).smul (cont_mrep M0 hM0c)
    have htwH := res_cont (l := l) H _ htw
    have htwcr : IsCr (φ.comp H.subtype) ((twist k⁻¹ (mrep M0)).comp H.subtype : Representation E H (Fin n → E)) := by
      refine (admissible_of_bilinear_openSubgroup_galois _ hφH ((chRep k⁻¹).comp H.subtype : Representation E H E)
        ((mrep M0).comp H.subtype : Representation E H (Fin n → E)) _ (res_cont (l := l) H _ (hch _ hkc'))
        (res_cont (l := l) H _ (cont_mrep M0 hM0c)) htwH
        ((LinearMap.lsmul E (Fin n → E)).restrictScalars₁₂ ℚ_[l] ℚ_[l]) ?_ ?_).1 hkcr' h0
      · intro g x y
        simp [chRep, twist, smul_smul, mul_comm]
      · rw [eq_top_iff]
        intro x _
        exact Submodule.subset_span ⟨(1, x), by simp⟩
    have hdr : IsDr φ (twist k⁻¹ (mrep M0)) :=
      ((isCrys_isDR_restrict_openSubgroup φ hφ _ htw).2 H hH).2.2 ((isCrys_isDR_restrict_openSubgroup _ hφH _ htwH).1 htwcr)
    let ψ : Fin n → Γ →* Eˣ := fun i => k⁻¹ * κ i.castSucc
    have hfil : ∀ S : Set (Γ →* Eˣ), (∀ i, ψ i ∈ S) → FiltBy (twist k⁻¹ (mrep M0)) S := by
      intro S hS
      refine filt_std _ S ψ hS ?_
      intro g i x hx
      obtain ⟨a, b⟩ := tri_apply M0 htri0 g i x hx
      have e : ∀ j, twist k⁻¹ (mrep M0) g x j = ((k⁻¹ g : Eˣ) : E) * mrep M0 g x j := fun j => rfl
      refine ⟨fun j hj => by rw [e, a j hj, mul_zero], ?_⟩
      have : M0 g i i = κ i.castSucc g := hdiag g _
      rw [e, b, this]
      simp [ψ, mul_assoc]
    have hpos : Positive φ (twist k⁻¹ (mrep M0)) := by
      refine ⟨hdr, hfil _ fun i => ⟨w i.castSucc - w (Fin.last n), ?_, H, hH, ?_⟩⟩
      · have := hw (Fin.castSucc_lt_last i)
        omega
      · intro g hgH hg
        simp only [ψ, MonoidHom.mul_apply, MonoidHom.inv_apply, hk, hI _ g hgH hg]
        rw [zpow_sub]
        exact mul_comm _ _
    have hdual : H0dual ((cycA l l E).comp φ) (twist k⁻¹ (mrep M0)) = ⊥ := by
      refine h0dual_none (hfil (Set.range ψ) fun i => ⟨i, rfl⟩) _ ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨g, hg⟩ := hne _ _ (Fin.castSucc_lt_last i)
      refine ⟨g, fun h => hg ?_⟩
      have h' : (ψ i g : E) = (cycA l l E (φ g) : E) := h
      rw [← h']
      simp [ψ, hk]
    have hF := prF hP φ hφ (twist k⁻¹ (mrep M0)) htw hpos hdual
    let c : Γ → Fin n → E := fun g i => ((k⁻¹ g : Eˣ) : E) * M g i.castSucc (Fin.last n)
    have hc : c ∈ Z1 (twist k⁻¹ (mrep M0)) := by
      refine ⟨continuous_pi fun i => hkc'.mul (hM _ _), fun g h => funext fun i => ?_⟩
      change ((k⁻¹ (g * h) : Eˣ) : E) * M (g * h) i.castSucc (Fin.last n) =
        ((k⁻¹ g : Eˣ) : E) * M g i.castSucc (Fin.last n) + ((k⁻¹ g : Eˣ) : E) *
          ∑ j : Fin n, M g i.castSucc j.castSucc * (((k⁻¹ h : Eˣ) : E) * M h j.castSucc (Fin.last n))
      have e : ((k⁻¹ h : Eˣ) : E) * (k h : E) = 1 := by simp
      have e2 : ∑ j : Fin n, M g i.castSucc j.castSucc * (((k⁻¹ h : Eˣ) : E) * M h j.castSucc (Fin.last n)) =
          ((k⁻¹ h : Eˣ) : E) * ∑ j : Fin n, M g i.castSucc j.castSucc * M h j.castSucc (Fin.last n) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [map_mul, map_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, hdiag, ← hk, Units.val_mul, e2]
      linear_combination ((k⁻¹ g : Eˣ) : E) * M g i.castSucc (Fin.last n) * e
    rw [← hF] at hc
    refine (crExt φ hφ (mrep M0) (mrep M) (cont_mrep M0 hM0c) (cont_mrep M hM) k (pad n)
      (LinearMap.proj (Fin.last n)) (Pi.single (Fin.last n) 1) c ?_ ?_ (by simp) ?_ ?_ H hH h0 hkcr).2 hc
    · intro x y h
      funext j
      simpa using congrFun h j.castSucc
    · intro y
      constructor
      · intro h
        refine ⟨fun j => y j.castSucc, funext fun j => ?_⟩
        induction j using Fin.lastCases with
        | last => rw [pad_last]; exact h.symm
        | cast j => simp
      · rintro ⟨x, rfl⟩
        simp
    · intro g x
      funext j
      induction j using Fin.lastCases with
      | last =>
        simp [mrep_apply, Fin.sum_univ_castSucc, fun j : Fin n => htri g _ _ (Fin.castSucc_lt_last j)]
      | cast j => simp [mrep_apply, Fin.sum_univ_castSucc, hM0, topBlock]
    · intro g
      funext j
      induction j using Fin.lastCases with
      | last => simp [mrep_apply, Pi.single_apply, hdiag, hk]
      | cast j => simp [mrep_apply, Pi.single_apply, c, (Fin.castSucc_lt_last j).ne]
end UpperTheory.V.Z.Keep.PotentialOfUnlocked
namespace UpperTheory.V.Z.Keep.PotentialOfUnlocked
end UpperTheory.V.Z.Keep.PotentialOfUnlocked
end

set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
open UpperTheory.V.Z.Keep.PotentialOfUnlocked
namespace UpperTheory.V.Z.Keep
theorem _root_.solution (hP : LocalPublishedTheorems) {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (φ : Γ →* GQ l) (hφ : IsOpenEmbedding φ) {E : Type} [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] [IsTopologicalRing E] (H : Subgroup Γ) [H.Normal] (hH : IsOpen (H : Set Γ)) {n : ℕ}
    (t : Γ →* GL (Fin n) E) (ht : ∀ i j, Continuous fun g => (t g : Matrix (Fin n) (Fin n) E) i j)
    (κ : Fin n → Γ →* Eˣ) (w : Fin n → ℤ) (htri : UpperTri t κ) (hw : StrictAnti w)
    (hI : ∀ i, ∀ g ∈ H, φ g ∈ Iq l → κ i g = cycA l l E (φ g) ^ w i)
    (hne : ∀ i j, i < j → ∃ g, (κ i g : E) ≠ (κ j g : E) * (cycA l l E (φ g) : E)) : CrOn φ (colRep t) H :=
  key hP φ hφ H hH n ((Units.coeHom _).comp t) ht κ w (fun g => (htri g).1) (fun g => (htri g).2) hw hI hne
end UpperTheory.V.Z.Keep
