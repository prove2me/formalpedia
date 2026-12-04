-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.lOneOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:33:06.845289+00:00
-- url     : https://prove2.me/submissions/8cde70f9-5a19-4eca-822e-52d7e70fd2cd

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_9d.hex_15.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsOfMemKOne
import Definitions.hex_6d.hex_d7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoRes
import Definitions.hex_24.hex_c4.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsIneOfVEqOne
import Definitions.hex_28.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
import Definitions.hex_10.hex_75.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalUnr
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_51.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinInertiaIsUnitAt
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegerApproxUnitAdicCompletion
import Definitions.hex_5f.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_EqTraceSmulOfFinrankOne
import Theorems.hex_16.hex_a9.Thm_DiscreteGroups_sglob_DzType_ine_restrict
import Theorems.hex_e6.hex_ea.Thm_DiscreteGroups_sglob_DzType_tau_scalar
import Theorems.hex_c6.hex_40.Thm_DiscreteGroups_sglob_DzIso_resCard_eq
import Theorems.hex_db.hex_9b.Thm_DiscreteGroups_sglob_DzIso_v_le_iff
import Theorems.hex_8a.hex_bd.Thm_DiscreteGroups_sglob_DzIso_v_lt_iff
import Theorems.hex_ba.hex_f5.Thm_DiscreteGroups_sglob_DzType_exists_ine_of_res
import Theorems.hex_2d.hex_3d.Thm_DiscreteGroups_sglob_DzType_isTotallyComplex_of_algebra
import Theorems.hex_26.hex_fb.Thm_DiscreteGroups_sglob_DzType_natCast_mem_of_normV
import Theorems.hex_80.hex_f3.Thm_Formalism_DivisionValues_exponent_index_lattice_coe_natCast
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
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_25.hex_e3.Thm_GlobalTheory_ArtinInertia_isUnitAt_artin_ine
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_LocGL_exists_smooth_hasCentralChar
import Theorems.hex_9a.hex_02.Thm_GlobalTheory_LocGL_hasCentralChar_of_equiv
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_a1.hex_68.Thm_GlobalTheory_LocLanglands_resCard_eq_normV
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ac.hex_1c.Thm_GlobalTheory_WeilDeligne_WD_card_eig
import Theorems.hex_2f.hex_0d.Thm_GlobalTheory_WeilDeligne_WD_charPol_eq_prod
import Theorems.hex_63.hex_13.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem_Ine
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
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_unit_completion_approx_integer
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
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
import Theorems.hex_53.hex_2b.Thm_PI_CharIdemW_central
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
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
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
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



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL Matrix
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution : LOneOf := by
  intro HT E E' Ω _ _ _ _ _ _ _ _ _ _ _ _ g _ A w h w' h' rc hrc i hi n hn hn1 hg hN a' ha' K _ _ red hr hk θ hθ τ
    hτ hf σ hs ξ hξ hξf
  subst hn1
  obtain ⟨a, ha, ε, hε, hL⟩ := hrc
  have : IsTotallyComplex E' := isTotallyComplex_of_algebra (E := E)
  have hgp : g.Prime := Fact.out

  obtain ⟨ω, -, hω⟩ := exists_smooth_hasCentralChar σ.smooth σ.irr
  have hωx : HasCentralChar (cls σ).rep ω := hasCentralChar_of_equiv (equivRep σ) hω

  have hωu : ∀ u : ℤ_[g]ˣ, ∀ U : (w.adicCompletion E)ˣ, (U : w.adicCompletion E) = i ((u : ℤ_[g]) : ℚ_[g]) →
      ∀ zc : Kˣ, (zc : K) = algebraMap (ZMod g) K (PadicInt.toZMod (u : ℤ_[g])) → (ω U : ℂ) = θ zc := by
    intro u U hU zc hzc
    obtain ⟨φ, hφ0, hφ⟩ := hs
    obtain ⟨v0, hv0⟩ : ∃ v0, φ v0 ≠ 0 := by
      by_contra hc
      exact hφ0 (LinearMap.ext fun v => not_not.1 fun hne => hc ⟨v, hne⟩)
    let k : GL (Fin 1) ℤ_[g] := GeneralLinearGroup.scalar (Fin 1) u
    have h1 := hφ k v0
    have hred : ((GlobalTheory.GLp.red g 1 k : Gn g 1) : Mt g 1) 0 0 = PadicInt.toZMod (u : ℤ_[g]) := by
      simp [k, GlobalTheory.GLp.red]
    rw [tau_scalar g K θ τ hf _ zc (by rw [hred, hzc]), map_smul] at h1
    have e : Matrix.GeneralLinearGroup.map i.toRingHom (GlobalTheory.GLp.inc g 1 k) = GeneralLinearGroup.scalar (Fin 1) U := by
      refine Units.ext (Matrix.ext fun a b => ?_)
      fin_cases a; fin_cases b
      simp [k, GlobalTheory.GLp.inc, hU]
    have h2 : (σ.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) (GlobalTheory.GLp.inc g 1 k) (φ v0) = (ω U : ℂ) • φ v0 := by
      show σ.ρ (Matrix.GeneralLinearGroup.map i.toRingHom (GlobalTheory.GLp.inc g 1 k)) (φ v0) = _
      rw [e, hω U]
    rw [h2] at h1
    exact (smul_left_injective ℂ hv0 h1).symm

  have hNw : normV w = g := by rw [← resCard_eq_normV w, DiscreteGroups.sglob.DzIso.resCard_eq i hi]
  have hN' : normV w' = g := by rw [hN, pow_one]
  have hgw' := natCast_mem_of_normV w' g 1 Nat.one_pos hN
  have hgw : ((g : ℕ) : 𝓞 E) ∈ w.asIdeal := by
    refine (h _).1 ?_
    have e1 : algebraMap E Ω (((g : ℕ) : 𝓞 E) : E) = algebraMap E' Ω (((g : ℕ) : 𝓞 E') : E') := by simp
    rw [e1]
    exact (h' _).2 hgw'
  have hmap : ∀ y : 𝓞 E, y ∈ w.asIdeal → algebraMap (𝓞 E) (𝓞 E') y ∈ w'.asIdeal := fun y hy => by
    refine (h' _).1 ?_
    have e1 : algebraMap E' Ω ((algebraMap (𝓞 E) (𝓞 E') y : 𝓞 E') : E') = algebraMap E Ω (y : E) :=
      (IsScalarTower.algebraMap_apply E E' Ω (y : E)).symm
    rw [e1]
    exact (h y).2 hy
  have hgw2 : ((g : ℕ) : 𝓞 E) ∉ w.asIdeal ^ 2 := fun hm => hg (by
    have hle : Ideal.map (algebraMap (𝓞 E) (𝓞 E')) w.asIdeal ≤ w'.asIdeal := Ideal.map_le_iff_le_comap.2 hmap
    have h2 := Ideal.mem_map_of_mem (algebraMap (𝓞 E) (𝓞 E')) hm
    rw [Ideal.map_pow] at h2
    have := Ideal.pow_right_mono hle 2 h2
    rwa [map_natCast] at this)

  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq ((g : ℕ) : Ω) (show 0 < g - 1 by have := hgp.two_le; omega)
  refine ⟨0, fun z => ?_⟩
  rw [pow_zero, pow_one]
  obtain ⟨t, x, hxz, hv⟩ := exists_ine_of_res g A w' h' 1 Nat.one_pos hN a' ha' K red hr hk z
  have hpol := hξf t x z hxz hv
  have htE := ine_restrict (E := E) t
  let s : Weil h := ineIncl h ⟨_, htE⟩
  rw [WD.inePol_of_mem_Ine _ htE] at hpol

  have hcard := WD.card_eig (rc (cls σ)) s
  rw [hL.dim] at hcard
  obtain ⟨α, hα⟩ := Multiset.card_eq_one.1 hcard
  have hprod := hL.central (cls σ) ω hωx s
  rw [hα, Multiset.prod_singleton] at hprod
  rw [WD.charPol_eq_prod, hα] at hpol
  simp only [Multiset.map_singleton, Multiset.prod_singleton, Finset.range_one, Finset.prod_singleton, pow_zero,
    pow_one] at hpol
  have hαξ : α = ((ξ z : ℂˣ) : ℂ) := by simpa using congrArg (Polynomial.eval 0) hpol
  have hξα : ((ξ z : ℂˣ) : ℂ) = α := hαξ.symm

  have hunit := GlobalTheory.ArtinInertia.isUnitAt_artin_ine h a ha ⟨_, htE⟩
  have hu1 : ‖i.symm (a s : w.adicCompletion E)‖ = 1 := by
    have hv1 : Valued.v (a s : w.adicCompletion E) = 1 := hunit
    have hle := (DiscreteGroups.sglob.DzIso.v_le_iff i hi (i.symm (a s : w.adicCompletion E))).1 (by
      rw [RingEquiv.apply_symm_apply, hv1])
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have := (DiscreteGroups.sglob.DzIso.v_lt_iff i hi (i.symm (a s : w.adicCompletion E))).2 hlt
    rw [RingEquiv.apply_symm_apply, hv1] at this
    exact lt_irrefl _ this
  let u : ℤ_[g]ˣ := PadicInt.mkUnits hu1
  have hu : (a s : w.adicCompletion E) = i ((u : ℤ_[g]) : ℚ_[g]) := by
    show _ = i (i.symm (a s : w.adicCompletion E))
    rw [RingEquiv.apply_symm_apply]

  obtain ⟨y, hy⟩ := GlobalTheory.unit_completion_approx_integer w (a s) hunit
  have hT' := HT E' Ω g A w' h' hgw' hg a' ha' π (by rw [hN']; exact hπ) t x hv
  have hT := HT E Ω g A w h hgw hgw2 a ha π (by rw [hNw]; exact hπ) ⟨_, htE⟩ y hy
  have hxy : A.valuation (algebraMap E' Ω (x : E') - algebraMap E Ω (y : E)) < 1 := by
    have e : algebraMap E' Ω (x : E') - algebraMap E Ω (y : E) =
        ((t : G E' Ω) π / π - algebraMap E Ω (y : E)) - ((t : G E' Ω) π / π - algebraMap E' Ω (x : E')) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT hT')
  set c : ZMod g := PadicInt.toZMod (u : ℤ_[g]) with hc
  have hym : y - (c.val : 𝓞 E) ∈ w.asIdeal := by
    have h1 : Valued.v (algebraMap E (w.adicCompletion E) ((y - (c.val : 𝓞 E) : 𝓞 E) : E)) < 1 := by
      have e : algebraMap E (w.adicCompletion E) ((y - (c.val : 𝓞 E) : 𝓞 E) : E) =
          -((a s : w.adicCompletion E) - algebraMap E (w.adicCompletion E) (y : E)) +
            i (((u : ℤ_[g]) : ℚ_[g]) - (c.val : ℚ_[g])) := by
        rw [map_sub, hu, map_natCast]
        push_cast
        ring
      rw [e]
      refine Valuation.map_add_lt _ (by rw [Valuation.map_neg]; exact hy) ?_
      refine (DiscreteGroups.sglob.DzIso.v_lt_iff i hi _).2 ?_
      have hk : (u : ℤ_[g]) - (c.val : ℤ_[g]) ∈ RingHom.ker (PadicInt.toZMod (p := g)) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, hc, sub_self]
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def,
        PadicInt.coe_sub, PadicInt.coe_natCast] at hk
      exact hk
    have h2 : w.valuation E ((y - (c.val : 𝓞 E) : 𝓞 E) : E) < 1 := by
      rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (R := 𝓞 E) w]
      exact h1
    exact (w.valuation_lt_one_iff_mem (K := E) _).1 h2
  have hA1 : A.valuation (algebraMap E Ω (y : E) - (c.val : Ω)) < 1 := by
    have := (h _).2 hym
    rw [show ((y - (c.val : 𝓞 E) : 𝓞 E) : E) = (y : E) - (c.val : E) by push_cast; ring, map_sub,
      map_natCast] at this
    exact this
  have hxm : x - (c.val : 𝓞 E') ∈ w'.asIdeal := by
    refine (h' _).1 ?_
    have e : algebraMap E' Ω ((x - (c.val : 𝓞 E') : 𝓞 E') : E') =
        (algebraMap E' Ω (x : E') - algebraMap E Ω (y : E)) + (algebraMap E Ω (y : E) - (c.val : Ω)) := by
      push_cast; ring
    rw [e]
    exact Valuation.map_add_lt _ hxy hA1
  have hzc : (z : K) = algebraMap (ZMod g) K c := by
    rw [← hxz]
    have := (RingHom.mem_ker.1 (hk ▸ hxm : x - (c.val : 𝓞 E') ∈ RingHom.ker red))
    rw [map_sub, map_natCast, sub_eq_zero] at this
    rw [this, ← map_natCast (algebraMap (ZMod g) K), ZMod.natCast_zmod_val]

  have hfin := hωu u (a s) hu z hzc
  refine Units.ext ?_
  rw [hξα, hprod]
  exact hfin
end DiscreteGroups.sglob.DzType
