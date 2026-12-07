-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.So.sOps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:14:24.210043+00:00
-- url     : https://prove2.me/submissions/6c56be69-42d2-44fd-a0be-b3ddc35601f7

import Definitions.hex_08.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_UnitaryThreeTestFunctionHeckeRelations
import Definitions.hex_f3.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_UfDg
import Definitions.hex_84.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_TorPart
import Definitions.hex_e3.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_FinOrbSub
import Definitions.hex_81.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_OutInvMulMem
import Definitions.hex_c8.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_RestrictedProductBoxFibre
import Definitions.hex_61.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_OutOrbit
import Definitions.hex_0f.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_OrbIff
import Definitions.hex_54.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_RpExistsUnique
import Definitions.hex_ab.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_LocalLevelOutsideSigma
import Definitions.hex_0d.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_IsIntegralLf
import Definitions.hex_52.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_IndicatorEqOneOfTrue
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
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
import Theorems.hex_25.hex_09.Thm_GlobalTheory_InfAdeleCM_bijective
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
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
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
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_ab.hex_29.Thm_UpperTheory_V_W_UniversalOrdinaryDeterminantRing_P3core_p2
import Theorems.hex_f3.hex_ca.Thm_UpperTheory_V_Z_Sym_Sig_eD_facts
import Theorems.hex_86.hex_a5.Thm_UpperTheory_V_Z_Sym_So_dMul
import Theorems.hex_7f.hex_09.Thm_UpperTheory_V_Z_Sym_So_datOk
import Theorems.hex_16.hex_1d.Thm_UpperTheory_V_Z_Sym_So_dcMap
import Theorems.hex_1b.hex_af.Thm_UpperTheory_V_Z_Sym_So_dcSub
import Theorems.hex_a5.hex_d3.Thm_UpperTheory_V_Z_Sym_So_elEx
import Theorems.hex_d9.hex_ae.Thm_UpperTheory_V_Z_Sym_So_opDc
import Theorems.hex_ca.hex_3e.Thm_UpperTheory_V_Z_Sym_So_torPart
import Theorems.hex_8b.hex_cb.Thm_UpperTheory_V_Z_Sym_So_uFBox
import Theorems.hex_89.hex_d5.Thm_UpperTheory_V_Z_Sym_So_uFMul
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.So
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
section Grp
private theorem indicator_eq_one_of_true {p : Prop} (h : p) : one p = 1 := if_pos h
private theorem one_f {p : Prop} (h : ¬ p) : one p = 0 := if_neg h
private theorem transfer {G : Type} [Group G] (S U2 : Subgroup G) (hS : S.Normal) (x : G) (U : Subgroup S)
    (hU : ∀ g : S, g ∈ U ↔ x⁻¹ * g * x ∈ U2) (a b : S) (hxa : Commute x (a : G)) (hxb : Commute x (b : G))
    (tor : ∀ u ∈ U2, ∃ c ∈ U2, u * c⁻¹ ∈ S ∧ c⁻¹ * u ∈ S ∧ Commute c (a : G) ∧ Commute c (b : G))
    (fa : UpperTheory.V.AlgebraTools.FinOrb U2 U2 (a : G)) :
    UpperTheory.V.AlgebraTools.FinOrb U U a ∧ (∀ y : S, y ∈ DC U a ↔ x⁻¹ * y * x ∈ DC U2 (a : G)) ∧
      (UF U2 (a : G) b → UF U a b) := by
  let e : G →* G := (MulAut.conj x⁻¹).toMonoidHom
  have he : ∀ y, e y = x⁻¹ * y * x := fun y => by simp [e, MulAut.conj_apply]
  have hbij : Function.Bijective e := (MulAut.conj x⁻¹).bijective
  have hfix : ∀ y : G, Commute x y → e y = y := fun y h => by
    rw [he, mul_assoc, ← h.eq, inv_mul_cancel_left]
  obtain ⟨h1, h2, h3, -⟩ := dcMap G G ℂ e hbij U2 (a : G) (b : G)
  rw [hfix _ hxa] at h1 h2 h3
  rw [hfix _ hxb] at h3
  have hUe : U = (U2.comap e).subgroupOf S := by
    ext g
    rw [hU g, Subgroup.mem_subgroupOf, Subgroup.mem_comap, he]
  subst hUe
  have hc : ∀ u ∈ U2.comap e, ∃ c ∈ U2.comap e, c * (a : G) = a * c ∧ c * (b : G) = b * c ∧ u * c⁻¹ ∈ S ∧ c⁻¹ * u ∈ S := by
    intro u hu
    obtain ⟨c, hc, c1, c2, c3, c4⟩ := tor (e u) hu
    refine ⟨x * c * x⁻¹, ?_, ((hxa.mul_left c3).mul_left hxa.inv_left).eq,
      ((hxb.mul_left c4).mul_left hxb.inv_left).eq, ?_, ?_⟩
    · rw [Subgroup.mem_comap, he]
      have : x⁻¹ * (x * c * x⁻¹) * x = c := by group
      rwa [this]
    · have := hS.conj_mem _ c1 x
      rw [he] at this
      have e1 : x * (x⁻¹ * u * x * c⁻¹) * x⁻¹ = u * (x * c * x⁻¹)⁻¹ := by group
      rwa [e1] at this
    · have := hS.conj_mem _ c2 x
      rw [he] at this
      have e1 : x * (c⁻¹ * (x⁻¹ * u * x)) * x⁻¹ = (x * c * x⁻¹)⁻¹ * u := by group
      rwa [e1] at this
  have hc' : ∀ u ∈ U2.comap e, ∃ c ∈ U2.comap e, c * (a : G) = a * c ∧ u * c⁻¹ ∈ S ∧ c⁻¹ * u ∈ S := fun u hu => by
    obtain ⟨c, m, p, -, q⟩ := hc u hu
    exact ⟨c, m, p, q⟩
  obtain ⟨f, d, ufs, -⟩ := dcSub G ℂ S (U2.comap e) a (h2.2 fa) hc' hS
  refine ⟨f, fun y => ?_, fun h => ufs b hc (h3.2 h)⟩
  rw [d y, h1 (y : G), he]
private theorem form_inv {Γ G V : Type} [Group Γ] [Group G] [AddCommGroup V] [Module ℂ V] (B : Base Γ G V) (hω : B.ω = 1)
    (φ : B.Forms) (u : G) (hu : u ∈ B.U) (y : G) : φ.1 (y * u) = φ.1 y := by
  have h := φ.2.2 y ⟨u, hu⟩
  rw [hω] at h
  simpa using h
end Grp
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem val_unif_le : valuation k (unif k : k) ≤ 1 := by
  have hex : ∃ x : kˣ, valuation k (x : k) = uniformizer k := by
    obtain ⟨x, hx⟩ := valuation_surjective (uniformizer k)
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact uniformizer_ne_zero hx.symm
    exact ⟨Units.mk0 x h0, hx⟩
  have hu : valuation k (unif k : k) = uniformizer k := Classical.epsilon_spec hex
  rw [hu]
  exact uniformizer_lt_one.le
private theorem val_le_one {t : kˣ} (h : valuation k (t : k) < valuation k (unif k : k) ^ 2) :
    valuation k (t : k) ≤ 1 :=
  (h.trans_le (pow_le_one' val_unif_le 2)).le
private theorem dom_pair {t : kˣ} (h : valuation k (t : k) < valuation k (unif k : k) ^ 2) : Dom ![t, t⁻¹] := by
  have h1 := val_le_one h
  have h2 : 1 ≤ valuation k ((t⁻¹ : kˣ) : k) := by
    have e : valuation k (t : k) * valuation k ((t⁻¹ : kˣ) : k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc (1 : _) = valuation k (t : k) * valuation k ((t⁻¹ : kˣ) : k) := e.symm
      _ ≤ 1 * valuation k ((t⁻¹ : kˣ) : k) := mul_le_mul_left h1 _
      _ = _ := one_mul _
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact h1.trans h2
  · exact absurd hij (by decide)
  · exact le_rfl
end Local
section Glob
variable {F : Type} [Field F] [NumberField F] {Δ : F}
private theorem sa_normal : (SA Δ).Normal := by
  refine ⟨fun n hn g => Subgroup.mem_iInf.2 fun v => ?_⟩
  have h1 : (rpg _ _).p v n ∈ SU (cv v Δ) := Subgroup.mem_iInf.1 hn v
  have := (MonoidHom.normal_ker _ : (SU (cv v Δ)).Normal).conj_mem _ h1 ((rpg _ _).p v g)
  show (rpg _ _).p v (g * n * g⁻¹) ∈ SU (cv v Δ)
  rwa [map_mul, map_mul, map_inv]
private theorem fs_loc (A : SD Δ) (hA : A.Ok) (t : Dat.Par F) (g y : DA Δ) (hg : A.IsElD g (SD.dS t)) (v : Pl F) (h : v ∈ A.Sg) :
    A.dat.fSv t v (y.1 v) = one (y.1 v ∈ DC (A.dat.J2v v) (g.1 v)) := by
  classical
  obtain ⟨-, -, hS, -, -⟩ := datOk F Δ A hA
  have h' : v ∈ A.dat.Sg := h
  have hSv : A.dat.S v = (A.V v).data (A.hs v h) (A.Ry v) (A.χ v) := dif_pos h
  have hJ : A.dat.J2v v = ((A.V v).J 2).comap (eD (A.hs v h)) := by
    refine (if_pos h').trans ?_
    rw [hSv]
    rfl
  have hf : A.dat.fSv t v (y.1 v) = (A.dat.S v).fS (t v) (y.1 v) := if_pos h'
  obtain ⟨hbij, -⟩ := eD_facts (Kv v) (Ov v) (hS v h).1 (hS v h).2.1 _ _ (A.hs v h) (hS v h).2.2.1
  have hd := (dcMap _ _ ℂ (eD (A.hs v h)) hbij ((A.V v).J 2) (g.1 v) (g.1 v)).1 (y.1 v)
  rw [hg.1 v h] at hd
  rw [hf, hSv, hJ]
  exact congrArg one (propext hd.symm)
private theorem fs_eq (A : SD Δ) (hA : A.Ok) (t : Dat.Par F) (g : DA Δ) (hg : A.IsElD g (SD.dS t)) (y : DA Δ) :
    A.dat.FS t y = one (y ∈ DC A.dat.U2 g) := by
  classical
  have hb : ∀ v ∉ A.Sg, A.dat.J2v v = KD _ (Ov v) := fun v hv => if_neg hv
  have hgU : ∀ v ∉ A.Sg, (rpg _ _).p v g ∈ A.dat.J2v v := fun v hv => by
    show g.1 v ∈ _
    rw [hg.2 v hv]
    exact one_mem _
  have hbox := (uFBox (Pl F) (DA Δ) (fun v => DX (cv v Δ)) (fun v => KD (cv v Δ) (Ov v)) A.dat.J2v (rpg _ _) A.Sg hb g hgU).1 y
  have hloc := fs_loc A hA t g y hg
  have hoff : ∀ v, v ∉ A.Sg → A.dat.fSv t v (y.1 v) = one (y.1 v ∈ KD _ (Ov v)) := fun v h => if_neg h
  by_cases hy : y ∈ DC A.dat.U2 g
  · rw [indicator_eq_one_of_true hy]
    have hm := hbox.1 hy
    refine (finprod_congr fun v => ?_).trans finprod_one
    by_cases h : v ∈ A.Sg
    · exact (hloc v h).trans (indicator_eq_one_of_true (hm.1 v h))
    · have h2 := hm.2 v h
      rw [hb v h] at h2
      exact (hoff v h).trans (indicator_eq_one_of_true h2)
  · rw [one_f hy]
    have hex : ∃ v, A.dat.fSv t v (y.1 v) = 0 := by
      by_contra hc
      push_neg at hc
      refine hy (hbox.2 ⟨fun v h => ?_, fun v h => ?_⟩)
      · by_contra c
        exact hc v ((hloc v h).trans (one_f c))
      · rw [hb v h]
        by_contra c
        exact hc v ((hoff v h).trans (one_f c))
    obtain ⟨v, hv⟩ := hex
    refine finprod_eq_zero _ v hv ?_
    refine (A.Sg.finite_toSet.union (Filter.eventually_cofinite.1
      (show ∀ᶠ v in Filter.cofinite, y.1 v ∈ KD (cv v Δ) (Ov v) from y.2))).subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hw ((hoff w hc.1).trans (indicator_eq_one_of_true hc.2))
private theorem commute_of_off_of_isElD (A : SD Δ) (x : DA Δ) (hx : A.dat.Off x) (g : DA Δ) (d : ParN F 2) (hg : A.IsElD g d) : Commute x g := by
  refine Subtype.ext (funext fun v => ?_)
  show x.1 v * g.1 v = g.1 v * x.1 v
  by_cases h : v ∈ A.Sg
  · rw [hx v h, one_mul, mul_one]
  · rw [hg.2 v h, one_mul, mul_one]
private theorem key {V : Type} [AddCommGroup V] [Module ℂ V] (A : SD Δ) (hA : A.Ok) (ch : F → ℂ) (x : DA Δ)
    (B : Base (SU Δ) (SA Δ) V) (hx : A.dat.Off x) (hB : A.dat.IsBS ch x B) (g g' : SA Δ) (d d' : ParN F 2)
    (hg : A.IsElD g d) (hg' : A.IsElD g' d') (hd : A.DomS d) (hd' : A.DomS d') :
    UpperTheory.V.AlgebraTools.FinOrb B.U B.U g ∧ (∀ y : SA Δ, y ∈ DC B.U g ↔ x⁻¹ * y * x ∈ DC A.dat.U2 (g : DA Δ)) ∧ UF B.U g g' := by
  obtain ⟨f, hm⟩ := dMul F Δ A hA g d hg
  obtain ⟨a1, a2, a3⟩ := transfer (SA Δ) A.dat.U2 sa_normal x B.U hB.U g g' (commute_of_off_of_isElD A x hx _ _ hg) (commute_of_off_of_isElD A x hx _ _ hg') (fun u hu => by
    obtain ⟨c, hc, c1, c2, c3⟩ := torPart F Δ A hA u hu
    exact ⟨c, hc, c1, c2, c3 _ _ hg, c3 _ _ hg'⟩) f
  exact ⟨a1, a2, a3 (hm g' d' hg' hd hd')⟩
private theorem dom_cone (A : SD Δ) (t : Dat.Par F) (ht : A.Cone t) : A.DomS (SD.dS t) := fun v hv => dom_pair (ht v hv)
private theorem p1 {V : Type} [AddCommGroup V] [Module ℂ V] (A : SD Δ) (hA : A.Ok) (ch : F → ℂ) (x : DA Δ)
    (B : Base (SU Δ) (SA Δ) V) (hx : A.dat.Off x) (hB : A.dat.IsBS ch x B) (t : Dat.Par F) (g : SA Δ)
    (ht : A.Cone t) (hg : A.IsElD g (SD.dS t)) :
    UpperTheory.V.AlgebraTools.FinOrb B.U B.U g ∧ A.dat.FSx t x = fun y => one (y ∈ DC B.U g) := by
  obtain ⟨f, d, -⟩ := key A hA ch x B hx hB g g _ _ hg hg (dom_cone A t ht) (dom_cone A t ht)
  refine ⟨f, funext fun y => ?_⟩
  show A.dat.FS t (x⁻¹ * y * x) = _
  rw [fs_eq A hA t g hg]
  exact congrArg one (propext (d y).symm)
private theorem p2 {V : Type} [AddCommGroup V] [Module ℂ V] (A : SD Δ) (hA : A.Ok) (ch : F → ℂ) (x : DA Δ)
    (B : Base (SU Δ) (SA Δ) V) (hx : A.dat.Off x) (hB : A.dat.IsBS ch x B) (t : Dat.Par F) (g : SA Δ)
    (ht : A.Cone t) (hg : A.IsElD g (SD.dS t)) (φ : B.Forms) :
    ((Base.Tw.one B).R (A.dat.FSx t x) φ).1 = dcF B.U g φ.1 := by
  obtain ⟨f, e⟩ := p1 A hA ch x B hx hB t g ht hg
  rw [e]
  exact (opDc _ _ _ B hB.ω g f).2 φ
private theorem cone_mul (A : SD Δ) (t t' : Dat.Par F) (ht : A.Cone t) (ht' : A.Cone t') : A.Cone (t * t') := fun v hv => by
  have h1 := val_le_one (ht' v hv)
  show valuation (Kv v) ((t v * t' v : (Kv v)ˣ) : Kv v) < _
  rw [Units.val_mul, map_mul]
  exact (mul_le_of_le_one_right' h1).trans_lt (ht v hv)
private theorem dS_mul (t t' : Dat.Par F) : SD.dS (t * t') = SD.dS t * SD.dS t' := by
  funext v i
  fin_cases i <;> simp [SD.dS, mul_comm]
private theorem p3a {V : Type} [AddCommGroup V] [Module ℂ V] (A : SD Δ) (hA : A.Ok) (ch : F → ℂ) (x : DA Δ)
    (B : Base (SU Δ) (SA Δ) V) (hx : A.dat.Off x) (hB : A.dat.IsBS ch x B) (t t' : Dat.Par F)
    (ht : A.Cone t) (ht' : A.Cone t') (gs gs' : SA Δ) (hg : A.IsElD gs (SD.dS t)) (hg' : A.IsElD gs' (SD.dS t'))
    (hm' : A.IsElD ((gs * gs' : SA Δ) : DA Δ) (SD.dS (t * t'))) (φ : B.Forms) :
    ((Base.Tw.one B).R (A.dat.FSx (t * t') x) φ).1 =
      ((Base.Tw.one B).R (A.dat.FSx t x) ((Base.Tw.one B).R (A.dat.FSx t' x) φ)).1 := by
  have htt := cone_mul A t t' ht ht'
  have k1 := key A hA ch x B hx hB gs gs' _ _ hg hg' (dom_cone A t ht) (dom_cone A t' ht')
  have fb := (p1 A hA ch x B hx hB t' gs' ht' hg').1
  have fab := (p1 A hA ch x B hx hB (t * t') (gs * gs') htt hm').1
  rw [p2 A hA ch x B hx hB (t * t') (gs * gs') htt hm' φ, p2 A hA ch x B hx hB t gs ht hg,
    p2 A hA ch x B hx hB t' gs' ht' hg' φ]
  exact (uFMul _ V B.U gs gs' k1.1 fb fab k1.2.2 φ.1 fun u hu y => form_inv B hB.ω φ u hu y).symm
private theorem p3 {V : Type} [AddCommGroup V] [Module ℂ V] (A : SD Δ) (hA : A.Ok) (ch : F → ℂ) (x : DA Δ)
    (B : Base (SU Δ) (SA Δ) V) (hx : A.dat.Off x) (hB : A.dat.IsBS ch x B) (t t' : Dat.Par F)
    (ht : A.Cone t) (ht' : A.Cone t') :
    (Base.Tw.one B).R (A.dat.FSx (t * t') x) = (Base.Tw.one B).R (A.dat.FSx t x) * (Base.Tw.one B).R (A.dat.FSx t' x) := by
  have hE := elEx F Δ A hA
  have hElMul := hE.2.2.2.1
  have hElS := hE.2.2.2.2
  obtain ⟨g, hg⟩ := (hE.2.1 (SD.dS t)).exists
  obtain ⟨g', hg'⟩ := (hE.2.1 (SD.dS t')).exists
  have hm : A.IsElD (g * g') (SD.dS (t * t')) := by
    rw [dS_mul]
    exact hElMul g g' _ _ hg hg'
  refine LinearMap.ext fun φ => Subtype.ext ?_
  exact p3a A hA ch x B hx hB t t' ht ht' ⟨g, hElS g t hg⟩ ⟨g', hElS g' t' hg'⟩ hg hg' hm φ
end Glob
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.So
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.Sym.So
theorem _root_.solution :
    UpperTheory.V.Z.Sym.So.SOps := by
  intro F _ _ Δ A hA V _ _ ch x B hx hB
  exact ⟨fun t g ht hg => p1 A hA ch x B hx hB t g ht hg, fun t g ht hg φ => p2 A hA ch x B hx hB t g ht hg φ,
    fun t t' ht ht' => p3 A hA ch x B hx hB t t' ht ht'⟩
end UpperTheory.V.Z.Sym.So
