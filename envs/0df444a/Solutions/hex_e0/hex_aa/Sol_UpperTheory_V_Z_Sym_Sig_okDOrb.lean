-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.okDOrb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:55:17.089936+00:00
-- url     : https://prove2.me/submissions/e27da37e-f7ac-45f9-aa72-16a0a7567456

import Definitions.hex_7a.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_HodgeTateFromSandwich
import Definitions.hex_0d.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_IsIntegralLf
import Definitions.hex_3f.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_OrbMap
import Definitions.hex_27.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_ModelD
import Definitions.hex_7d.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_OrbitalIntegralGL2Formula
import Definitions.hex_61.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_OkS
import Definitions.hex_6c.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_OkKValLt
import Definitions.hex_76.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_IsIntegralOfEv
import Definitions.hex_4e.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_StabFin
import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_ScMemIff
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_FinFacts
import Definitions.hex_25.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_OkDOrb
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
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
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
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
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_97.hex_c2.Thm_UpperTheory_V_Hi_GlAx_unif_spec
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_f3.hex_ca.Thm_UpperTheory_V_Z_Sym_Sig_eD_facts
import Theorems.hex_1f.hex_54.Thm_UpperTheory_V_Z_Sym_Sig_eqZ
import Theorems.hex_1f.hex_6a.Thm_UpperTheory_V_Z_Sym_Sig_finFacts
import Theorems.hex_f7.hex_e1.Thm_UpperTheory_V_Z_Sym_Sig_modelD
import Theorems.hex_ed.hex_30.Thm_UpperTheory_V_Z_Sym_Sig_okK
import Theorems.hex_f3.hex_c5.Thm_UpperTheory_V_Z_Sym_Sig_okS
import Theorems.hex_e5.hex_b3.Thm_UpperTheory_V_Z_Sym_Sig_orbMap
import Theorems.hex_c2.hex_b1.Thm_UpperTheory_V_Z_Sym_Sig_orbital_integral_degree_one
import Theorems.hex_ee.hex_02.Thm_UpperTheory_V_Z_Sym_Sig_root_left
import Theorems.hex_78.hex_ee.Thm_UpperTheory_V_Z_Sym_Sig_root_right
import Theorems.hex_d4.hex_e8.Thm_UpperTheory_V_Z_Sym_Sig_roots
import Theorems.hex_b9.hex_03.Thm_UpperTheory_V_Z_Sym_Sig_stabFin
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
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.Z.Sym.Sig
open Loc Glob
private theorem scalar_comm {k : Type} [Field k] (z : kˣ) (g : GL (Fin 2) k) :
    GeneralLinearGroup.scalar (Fin 2) z * g = g * GeneralLinearGroup.scalar (Fin 2) z := by
  apply Units.ext
  simp only [GeneralLinearGroup.scalar, Units.val_mul]
  ext i j
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
private theorem conj_scalar {k : Type} [Field k] (c : kˣ) (w x : GL (Fin 2) k) :
    (GeneralLinearGroup.scalar (Fin 2) c * w)⁻¹ * x * (GeneralLinearGroup.scalar (Fin 2) c * w) = w⁻¹ * x * w := by
  have e := scalar_comm c x
  generalize GeneralLinearGroup.scalar (Fin 2) c = C at e ⊢
  calc (C * w)⁻¹ * x * (C * w) = w⁻¹ * C⁻¹ * (x * C) * w := by group
    _ = w⁻¹ * x * w := by rw [← e]; group
private theorem mt_conj {K : Type} [Field K] {Δ : K} (y g : DX Δ) :
    (mt (y⁻¹ * g * y)).trace = (mt g).trace ∧ (mt (y⁻¹ * g * y)).det = (mt g).det := by
  have e : mt (y⁻¹ * g * y) = mt y⁻¹ * (mt g * mt y) := by
    rw [← Matrix.mul_assoc]; rfl
  have e2 : mt y * mt y⁻¹ = 1 := by
    change mt (y * y⁻¹) = 1
    rw [mul_inv_cancel]; rfl
  constructor
  · rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, e2, Matrix.mul_one]
  · have e3 := congrArg Matrix.det e2
    rw [Matrix.det_mul, Matrix.det_one] at e3
    rw [e, Matrix.det_mul, Matrix.det_mul]
    linear_combination (mt g).det * e3
private theorem emb_comm {K : Type} [Field K] {Δ τ : K} {γ : DX Δ} {j : (Etau K τ)ˣ →* DX Δ}
    (h : IsEmb τ γ j) (u : (Etau K τ)ˣ) : (j u)⁻¹ * γ * j u = γ := by
  have e : j u * γ = γ * j u := by
    apply Subtype.ext
    apply Units.ext
    change mt (j u) * mt γ = mt γ * mt (j u)
    rw [h u]
    simp [add_mul, mul_add]
  rw [mul_assoc, ← e]
  group
private theorem re_im {K : Type} [Field K] {τ : K} {z : (Etau K τ)ˣ}
    (hz : (z : Etau K τ) = 1 + QuadraticAlgebra.omega) :
    (z : Etau K τ).re = 1 ∧ (z : Etau K τ).im = 1 := by
  rw [hz]
  simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
private theorem jz_facts {K : Type} [Field K] {Δ τ : K} {γ : DX Δ} {j : (Etau K τ)ˣ →* DX Δ}
    (hT : HasTr γ τ) (h : IsEmb τ γ j) {z : (Etau K τ)ˣ} (hz : (z : Etau K τ) = 1 + QuadraticAlgebra.omega) :
    (mt (j z)).trace = algebraMap K _ (2 + τ) ∧ (mt (j z)).det = algebraMap K _ (2 + τ) := by
  obtain ⟨h1, h2⟩ := re_im hz
  have e : mt (j z) = 1 + mt γ := by
    rw [h z, h1, h2, one_smul, one_smul]
  obtain ⟨hd, ht⟩ := hT
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two] at ht
  rw [e, map_add, map_ofNat]
  constructor
  · rw [Matrix.trace_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq]
    linear_combination ht
  · rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    linear_combination hd + ht
private theorem two_add_ne {K : Type} [Field K] {Δ τ : K} {γ : DX Δ} {j : (Etau K τ)ˣ →* DX Δ}
    (hT : HasTr γ τ) (h : IsEmb τ γ j) {z : (Etau K τ)ˣ} (hz : (z : Etau K τ) = 1 + QuadraticAlgebra.omega) :
    2 + τ ≠ 0 := by
  intro h0
  have hu : IsUnit (mt (j z)).det := (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)
  rw [(jz_facts hT h hz).2, h0, map_zero] at hu
  exact not_isUnit_zero hu
private theorem dg_scalar {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (c : kˣ) (d : Fin 2 → kˣ) : dg (fun i => c * d i) = GeneralLinearGroup.scalar (Fin 2) c * dg d := by
  have e : ((GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = diagonal fun _ => (c : k) := by
    simp [GeneralLinearGroup.scalar]
  apply Units.ext
  rw [Units.val_mul, e, dg, dg, val_diagT, val_diagT, Matrix.diagonal_mul_diagonal]
  simp
private theorem move_central {G : Type} [Group G] (C g D W : G) (hc : ∀ x, C * x = x * C) :
    W⁻¹ * (g * (C * D) * g⁻¹ * W) = C * ((g⁻¹ * W)⁻¹ * D * (g⁻¹ * W)) := by
  have e5 : g * (C * D) = C * (g * D) := by rw [← mul_assoc, ← hc g, mul_assoc]
  have e6 : W⁻¹ * C = C * W⁻¹ := (hc _).symm
  calc W⁻¹ * (g * (C * D) * g⁻¹ * W) = (W⁻¹ * C) * (g * D * g⁻¹ * W) := by rw [e5]; group
    _ = _ := by rw [e6]; group
private theorem evU_val {K : Type} [Field K] {τ a : K} (h : a * a = τ * a - 1) (z : (Etau K τ)ˣ) :
    ((evU h z : Kˣ) : K) = (z : Etau K τ).re + a * (z : Etau K τ).im := rfl
private theorem quot_pow_zero {R : Type} [CommRing R] (I : Ideal R) : Subsingleton (R ⧸ I ^ 0) :=
  Ideal.Quotient.subsingleton_iff.2 (by rw [pow_zero, Ideal.one_eq_top])
private theorem uc_relIndex (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m : ℕ) :
    (Uc k m).relIndex (Uo k) ≠ 0 := by
  cases m with
  | succ c => exact (finFacts k (Lev.deep k c)).1
  | zero =>
    refine fun h => (finFacts k (Lev.deep k 0)).1 (Subgroup.relIndex_eq_zero_of_le_left (H := Uc k (0 + 1)) ?_ h)
    refine Subgroup.map_mono fun u _ => ?_
    rw [MonoidHom.mem_ker]
    apply Units.ext
    exact (quot_pow_zero _).elim _ _
private theorem diagonal_orbit_admissible : OkDOrb := by
  intro k _ _ _ _ O _ _ hO h2 Δ s hs hs0 V Ry hRy χ hχ t ht S τ γ j hτ hTr hE z hz
  obtain ⟨hbij, -, -, -, -, hZJ⟩ := eD_facts k O hO h2 Δ s hs hs0
  have hZ : ZD Δ ⊔ S.J2 = (V.ZJ 2).comap (eD hs) := (hZJ V).symm
  suffices key : ∀ U : Subgroup (DX Δ), U = (V.ZJ 2).comap (eD hs) →
      (FinOrb j (MonoidHom.id _) U (S.fS t) γ ∧ FinOrb j (MonoidHom.id _) U (S.fK t) (j z) ∧
      orb j (Cint O τ) (MonoidHom.id _) U (S.fS t) γ = S.cS * UpperTheory.V.Z.Sym.Glob.one (Ind S.H τ t) ∧
      orb j (Cint O τ) (MonoidHom.id _) U (S.fK t) (j z) = S.cK * UpperTheory.V.Z.Sym.Glob.one (Ind S.H τ t) ∧
      (Ind S.H τ t → ∀ y : DX Δ ⧸ U, ((MulAction.stabilizer (DX Δ) y).comap j).relIndex (Cint O τ) ≠ 0)) from key _ hZ
  intro U hU
  subst hU
  have ht' : valuation k (t : k) < valuation k (unif k : k) ^ 2 := ht
  have hu1 : valuation k (unif k : k) < 1 := by
    rw [GlAx.unif_spec]; exact uniformizer_lt_one
  have ht1 : valuation k (t : k) < 1 := ht'.trans_le (pow_le_one₀ zero_le hu1.le)
  by_cases hI : Ind S.H τ t
  · have hI' := hI
    obtain ⟨h, hh, rfl⟩ := hI'
    have hh' : h ∈ V.H := hh
    have ha : valuation k ((t * h : kˣ) : k) < 1 := by
      have h1 : valuation k (h : k) = 1 := V.H_le hh'
      rw [Units.val_mul, map_mul, h1, mul_one]
      exact ht1
    obtain ⟨g₀, hγ, hj⟩ := modelD k O hO h2 Δ s hs hs0 (t * h) ha γ j hTr hE
    obtain ⟨hsurj, hC, -⟩ := roots k O hO (t * h) ha
    have hχ' : ∀ u ∈ V.H, χ u = 1 := fun u hu => hχ u (V.H_le hu)
    obtain ⟨-, hmem, hd⟩ := eqZ k V χ hχ' 2 (by norm_num)
    have hSD : SDom ![t, 1] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simpa using ht1
    obtain ⟨-, -, hinvZ, -⟩ := hd ![t, 1] hSD
    have hinvS : ∀ u ∈ V.ZJ 2, ∀ x, V.quaternionDoubleCosetIndicator t (u⁻¹ * x * (MonoidHom.id _) u) = V.quaternionDoubleCosetIndicator t x := by
      intro u hu x
      obtain ⟨c, w, hw, rfl⟩ := (hmem u).1 hu
      rw [MonoidHom.id_apply, conj_scalar]
      have e : w⁻¹ * x * w ∈ V.DC ![t, t⁻¹] ↔ x ∈ V.DC ![t, t⁻¹] := by
        constructor
        · rintro ⟨p, hp, q, hq, e⟩
          refine ⟨w * p, mul_mem hw hp, q * w⁻¹, mul_mem hq (inv_mem hw), ?_⟩
          calc x = w * (w⁻¹ * x * w) * w⁻¹ := by group
            _ = _ := by rw [e]; group
        · rintro ⟨p, hp, q, hq, rfl⟩
          exact ⟨w⁻¹ * p, mul_mem (inv_mem hw) hp, q * w, mul_mem hq hw, by group⟩
      rw [Lev.quaternionDoubleCosetIndicator, Lev.quaternionDoubleCosetIndicator, propext e]
    have hinvK : ∀ u ∈ V.ZJ 2, ∀ x, V.twistedCentralTestFunction χ t (u⁻¹ * x * (MonoidHom.id _) u) = V.twistedCentralTestFunction χ t x := by
      intro u hu x
      obtain ⟨c, w, hw, rfl⟩ := (hmem u).1 hu
      rw [MonoidHom.id_apply, conj_scalar, Lev.twistedCentralTestFunction, Lev.twistedCentralTestFunction, hinvZ _ (inv_mem hw) _ hw x]
    have hcommK : ∀ u, (j u)⁻¹ * j z * (MonoidHom.id _) (j u) = j z := fun u => by
      rw [MonoidHom.id_apply, ← map_inv, ← map_mul, ← map_mul, mul_comm u⁻¹ z, inv_mul_cancel_right]
    obtain ⟨hoS, hfS, hst⟩ := orbMap _ _ _ (eD hs) hbij j (Cint O _) (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl)
      (V.ZJ 2) (V.quaternionDoubleCosetIndicator t) γ hinvS (emb_comm hE) inferInstance
    obtain ⟨hoK, hfK, -⟩ := orbMap _ _ _ (eD hs) hbij j (Cint O _) (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl)
      (V.ZJ 2) (V.twistedCentralTestFunction χ t) (j z) hinvK hcommK inferInstance
    obtain ⟨⟨hFS, hOS⟩, hK⟩ := orbital_integral_degree_one k V χ hχ t ht1 _ (evU (root_left (t * h))) (evU (root_right (t * h))) hsurj g₀
      ((eD hs).comp j) hj (t * h) ha
    obtain ⟨hre, him⟩ := re_im hz
    have hb : ((evU (root_right (t * h)) z : kˣ) : k) = 1 + ((t * h)⁻¹ : kˣ) := by
      rw [evU_val, hre, him, mul_one]
    have hzL : evU (root_left (t * h)) z = (t * h) * evU (root_right (t * h)) z := by
      apply Units.ext
      rw [Units.val_mul (t * h) _, hb, evU_val, hre, him, mul_one, mul_add, mul_one, Units.mul_inv, add_comm]
    obtain ⟨hFK, hOK⟩ := hK _ hb
    have hjz := hj z
    rw [hzL] at hjz
    rw [← hjz] at hFK hOK
    rw [← hγ] at hFS hOS
    have e1 : t * h / t ∈ V.H := by
      rw [mul_div_cancel_left]; exact hh'
    have f1 : UpperTheory.V.Z.Sym.Glob.one (t * h / t ∈ V.H) = 1 := if_pos e1
    have f2 : UpperTheory.V.Z.Sym.Glob.one (Ind S.H ((t * h : kˣ) + ((t * h)⁻¹ : kˣ) : k) t) = 1 := if_pos hI
    refine ⟨hfS.2 hFS, hfK.2 hFK, hoS.trans ?_, hoK.trans ?_, fun _ w => ?_⟩
    · rw [hC, hOS, f1, f2]
      simp [S, Lev.data]
    · rw [hC, hOK, f1, f2]
      simp [S, Lev.data]
    · obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
      have e := hst w
      change ((MulAction.stabilizer (DX Δ) (w : DX Δ ⧸ (V.ZJ 2).comap (eD hs))).comap j).relIndex _ ≠ 0
      rw [e, hC]
      obtain ⟨n, hn⟩ := stabFin k V 2 (g₀⁻¹ * eD hs w)
      set r := evU (root_left (t * h)) / evU (root_right (t * h)) with hr
      have hle : (Uc k n).comap r ≤
          (MulAction.stabilizer (GL (Fin 2) k) (eD hs w : GL (Fin 2) k ⧸ V.ZJ 2)).comap ((eD hs).comp j) := by
        intro u hu
        have hu' : r u ∈ Uc k n := hu
        have h3 := hn ![r u, 1] (by
          intro i
          fin_cases i
          · exact hu'
          · exact one_mem _)
        have ed : dg ![evU (root_left (t * h)) u, evU (root_right (t * h)) u] =
            GeneralLinearGroup.scalar (Fin 2) (evU (root_right (t * h)) u) * dg ![r u, 1] := by
          rw [← dg_scalar]
          congr 1
          funext i
          fin_cases i
          · simp [hr]
          · simp
        rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq,
          MonoidHom.comp_apply, hj, smul_eq_mul, ed]
        rw [move_central _ _ _ _ (scalar_comm _)]
        exact Subgroup.mul_mem_sup ⟨_, rfl⟩ h3
      refine fun h0 => uc_relIndex k n ?_
      have h1 := Subgroup.relIndex_eq_zero_of_le_left hle h0
      rwa [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hsurj] at h1
  · have hzS : ∀ y : DX Δ, S.fS t (y⁻¹ * γ * (MonoidHom.id _) y) = 0 := fun y => by
      by_contra hne
      refine hI ((okS k O hO h2 Δ s hs hs0 V Ry hRy χ hχ t ht).2.2 _ τ ?_ hne)
      refine ⟨?_, ?_⟩
      · rw [MonoidHom.id_apply, (mt_conj y γ).2]; exact hTr.1
      · rw [MonoidHom.id_apply, (mt_conj y γ).1]; exact hTr.2
    have hzK : ∀ y : DX Δ, S.fK t (y⁻¹ * j z * (MonoidHom.id _) y) = 0 := fun y => by
      by_contra hne
      obtain ⟨τ', hI', he⟩ := (okK k O hO h2 Δ s hs hs0 V Ry hRy χ hχ t ht).2.2 _ hne
      rw [MonoidHom.id_apply, (mt_conj y (j z)).1, (mt_conj y (j z)).2, (jz_facts hTr hE hz).1, (jz_facts hTr hE hz).2,
        ← map_pow, ← map_mul] at he
      have he' := (algebraMap k (Lsq k Δ)).injective he
      have hne2 := two_add_ne hTr hE hz
      have e : τ = τ' := by
        have : (2 + τ) * (τ - τ') = 0 := by linear_combination he'
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hne2)
      exact hI (e ▸ hI')
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h hI⟩
    · exact ⟨∅, fun y hy => absurd (hzS y) hy⟩
    · exact ⟨∅, fun y hy => absurd (hzK y) hy⟩
    · have e0 : UpperTheory.V.Z.Sym.Glob.one (Ind S.H τ t) = 0 := if_neg hI
      rw [e0, mul_zero]
      have hzS' : ∀ y : DX Δ, S.fS t (y⁻¹ * γ * y) = 0 := hzS
      simp [orb, wcount, hzS']
    · have e0 : UpperTheory.V.Z.Sym.Glob.one (Ind S.H τ t) = 0 := if_neg hI
      rw [e0, mul_zero]
      have hzK' : ∀ y : DX Δ, S.fK t (y⁻¹ * j z * y) = 0 := hzK
      simp [orb, wcount, hzK']
end UpperTheory.V.Z.Sym.Sig
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.Z.Sym.Sig
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Sig.OkDOrb := UpperTheory.V.Z.Sym.Sig.diagonal_orbit_admissible
end UpperTheory.V.Z.Sym.Sig
