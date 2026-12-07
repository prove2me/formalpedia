-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.orbital_integral_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:16:22.921228+00:00
-- url     : https://prove2.me/submissions/1efcd495-cd2f-4188-9c1f-8f1d4683b54c

import Definitions.hex_5d.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_ScalarComm
import Definitions.hex_4c.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_Contract
import Definitions.hex_89.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_ConjDiag
import Definitions.hex_7a.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_HodgeTateFromSandwich
import Definitions.hex_7d.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_OrbitalIntegralGL2Formula
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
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
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_c3.hex_48.Thm_UpperTheory_V_Z_Sym_Sig_conjDiag
import Theorems.hex_62.hex_a6.Thm_UpperTheory_V_Z_Sym_Sig_contract
import Theorems.hex_4f.hex_ef.Thm_UpperTheory_V_Z_Sym_Sig_orbZ
import Theorems.hex_ab.hex_29.Thm_UpperTheory_V_Z_Sym_Sig_pres_id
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
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem scal_eq (z : kˣ) : GeneralLinearGroup.scalar (Fin 2) z = dg (fun _ : Fin 2 => z) := by
  ext i j
  simp [dg, val_diagT, Matrix.diagonal_apply, Matrix.one_apply, GeneralLinearGroup.scalar]
private theorem scal_comm (z : kˣ) (g : GL (Fin 2) k) :
    GeneralLinearGroup.scalar (Fin 2) z * g = g * GeneralLinearGroup.scalar (Fin 2) z := by
  ext : 1
  simp only [Units.val_mul]
  exact (Matrix.scalar_commute (n := Fin 2) (z : k) (fun _ => Commute.all _ _) (g : Matrix (Fin 2) (Fin 2) k))
private theorem sdom2 {x y : kˣ} (h : valuation k (x : k) < valuation k (y : k)) : SDom ![x, y] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all
private theorem key (V : Lev k) {d : Fin 2 → kˣ} (hd : SDom d) {a b z : kˣ}
    (hab : valuation k (a : k) < valuation k (b : k)) {w : GL (Fin 2) k}
    (h : (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (w⁻¹ * dg ![a, b] * w) ∈ V.DC d) :
    ∃ (u : Fin 2 → kˣ), ∃ j ∈ V.J 2, w = dg u * j ∧ a / (z * d 0) ∈ V.H ∧ b / (z * d 1) ∈ V.H := by
  obtain ⟨j, hj, s, hs, E⟩ := contract k V 2 (MonoidHom.id _) (pres_id V 2) d hd _ h
  obtain ⟨s', hs', rfl⟩ := Subgroup.mem_map.mp hs
  simp only [Subgroup.mem_pi, Set.mem_univ, true_implies] at hs'
  have hv : ∀ i, valuation k ((s' i : kˣ) : k) = 1 := fun i => V.H_le (hs' i)
  have hE : (w * j)⁻¹ * dg ![a, b] * (w * j) = dg (fun i => z * s' i * d i) := by
    have c := scal_comm z j⁻¹
    calc (w * j)⁻¹ * dg ![a, b] * (w * j)
        = GeneralLinearGroup.scalar (Fin 2) z * (j⁻¹ * ((GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
            (w⁻¹ * dg ![a, b] * w)) * MonoidHom.id _ j) := by
          simp only [MonoidHom.id_apply, ← mul_assoc]
          rw [c]
          group
      _ = dg (fun i => z * s' i * d i) := by
          rw [E, scal_eq]
          simp only [dg, ← map_mul]
          congr 1
          funext i
          simp [mul_assoc]
  have hsd : SDom (fun i => z * s' i * d i) := by
    intro i i' hii
    simp only [Units.val_mul, map_mul, hv, mul_one]
    have hz0 : valuation k (z : k) ≠ 0 := by simp
    exact mul_lt_mul_of_pos_left (hd i i' hii) (zero_lt_iff.mpr hz0)
  obtain ⟨hab', u, hu⟩ := conjDiag k 2 ![a, b] _ (sdom2 hab) hsd (w * j) hE
  refine ⟨u, j⁻¹, inv_mem hj, ?_, ?_, ?_⟩
  · rw [← hu]
    group
  · have h0 : a = z * s' 0 * d 0 := congrFun hab' 0
    rw [h0, mul_right_comm, mul_div_cancel_left]
    exact hs' 0
  · have h1 : b = z * s' 1 * d 1 := congrFun hab' 1
    rw [h1, mul_right_comm, mul_div_cancel_left]
    exact hs' 1
private theorem orbit_of {T : Type} [Group T] (V : Lev k) {p q : T →* kˣ}
    (hpq : ∀ x : kˣ, ∃ t, p t / q t = x) {g₀ : GL (Fin 2) k} {ι : T →* GL (Fin 2) k}
    (hι : ∀ s, ι s = g₀ * dg ![p s, q s] * g₀⁻¹) {u : Fin 2 → kˣ} {j : GL (Fin 2) k} (hj : j ∈ V.J 2) :
    ∃ t, ∃ v ∈ V.ZJ 2, g₀ * (dg u * j) = ι t * g₀ * v := by
  obtain ⟨t, ht⟩ := hpq (u 0 / u 1)
  have hz : GeneralLinearGroup.scalar (Fin 2) (u 1 / q t) ∈ V.ZJ 2 := by
    show _ ∈ (GeneralLinearGroup.scalar (Fin 2)).range ⊔ V.J 2
    exact Subgroup.mem_sup_left (MonoidHom.mem_range.mpr ⟨_, rfl⟩)
  have hzj : GeneralLinearGroup.scalar (Fin 2) (u 1 / q t) * j ∈ V.ZJ 2 := by
    refine mul_mem hz ?_
    show _ ∈ (GeneralLinearGroup.scalar (Fin 2)).range ⊔ V.J 2
    exact Subgroup.mem_sup_right hj
  refine ⟨t, _, hzj, ?_⟩
  have h0 : u 0 = p t / q t * u 1 := by rw [ht, div_mul_cancel]
  have hu : u = ![p t, q t] * fun _ => u 1 / q t := by
    funext i
    fin_cases i
    · show u 0 = p t * (u 1 / q t)
      rw [h0, mul_div_assoc', div_mul_eq_mul_div]
    · show u 1 = q t * (u 1 / q t)
      rw [mul_div_cancel]
  rw [hι, scal_eq]
  conv_lhs => rw [hu]
  simp only [dg, map_mul]
  group
private theorem orb_congr' {T G : Type} [Group T] [Group G] (ι : T →* G) (C : Subgroup T) (θ : G →* G) (U : Subgroup G)
    {f f' : G → ℂ} (δ : G) (h : ∀ y, f (y⁻¹ * δ * θ y) = f' (y⁻¹ * δ * θ y)) :
    orb ι C θ U f δ = orb ι C θ U f' δ := by
  simp only [orb, h]
private theorem orb_smul' {T G : Type} [Group T] [Group G] (ι : T →* G) (C : Subgroup T) (θ : G →* G) (U : Subgroup G)
    (c : ℂ) (f : G → ℂ) (δ : G) :
    orb ι C θ U (fun g => c * f g) δ = c * orb ι C θ U f δ := by
  unfold orb wcount
  simp only [mul_left_comm _ c]
  exact (smul_finsum c _).symm
private theorem orb_zero' {T G : Type} [Group T] [Group G] (ι : T →* G) (C : Subgroup T) (θ : G →* G) (U : Subgroup G)
    (δ : G) : orb ι C θ U (fun _ => 0) δ = 0 := by
  simp [orb, wcount]
private theorem inv_gt {x : kˣ} (h : valuation k (x : k) < 1) : valuation k (x : k) < valuation k ((x⁻¹ : kˣ) : k) := by
  have hp : 0 < valuation k (x : k) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 x.ne_zero)
  rw [Units.val_inv_eq_inv_val, map_inv₀]
  exact h.trans ((one_lt_inv₀ hp).2 h)
private theorem key' (V : Lev k) {d : Fin 2 → kˣ} (hd : SDom d) {a b z : kˣ}
    (hab : valuation k (a : k) < valuation k (b : k)) (g₀ y : GL (Fin 2) k)
    (h : (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (y⁻¹ * (g₀ * dg ![a, b] * g₀⁻¹) * MonoidHom.id _ y) ∈ V.DC d) :
    ∃ (u : Fin 2 → kˣ), ∃ j ∈ V.J 2, y = g₀ * (dg u * j) ∧ a / (z * d 0) ∈ V.H ∧ b / (z * d 1) ∈ V.H := by
  have e : (g₀⁻¹ * y)⁻¹ * dg ![a, b] * (g₀⁻¹ * y) = y⁻¹ * (g₀ * dg ![a, b] * g₀⁻¹) * MonoidHom.id _ y := by
    simp only [MonoidHom.id_apply]; group
  obtain ⟨u, j, hj, hw, h1, h2⟩ := key V hd hab (w := g₀⁻¹ * y) (z := z) (by rw [e]; exact h)
  exact ⟨u, j, hj, by rw [← hw]; group, h1, h2⟩
private theorem fin_of {T : Type} [Group T] (V : Lev k) {d : Fin 2 → kˣ} (hd : SDom d) {a b : kˣ}
    (hab : valuation k (a : k) < valuation k (b : k)) {p q : T →* kˣ}
    (hpq : ∀ x : kˣ, ∃ t, p t / q t = x) {g₀ : GL (Fin 2) k} {ι : T →* GL (Fin 2) k}
    (hι : ∀ s, ι s = g₀ * dg ![p s, q s] * g₀⁻¹) (f : GL (Fin 2) k → ℂ)
    (hf : ∀ g, f g ≠ 0 → ∃ z : kˣ, (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈ V.DC d) :
    FinOrb ι (MonoidHom.id _) (V.ZJ 2) f (g₀ * dg ![a, b] * g₀⁻¹) := by
  refine ⟨{g₀}, fun y hy => ?_⟩
  obtain ⟨z, hz⟩ := hf _ hy
  obtain ⟨u, j, hj, rfl, -, -⟩ := key' V hd hab g₀ y hz
  obtain ⟨t, v, hv, e⟩ := orbit_of V hpq hι (u := u) hj
  exact ⟨t, g₀, by simp, v, hv, e⟩
end
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
namespace UpperTheory.V.Z.Sym.Sig
theorem _root_.solution : UpperTheory.V.Z.Sym.Sig.OrbitalIntegralGL2Formula := by
  intro k _ _ _ _ V χ hχ t ht T _ p q hpq g₀ ι hι a ha
  have hpq' : ∀ x : kˣ, ∃ s, p s / q s = x := fun x => by
    obtain ⟨s, hs⟩ := hpq x
    exact ⟨s, by simpa using hs⟩
  have htd : SDom ![t, t⁻¹] := sdom2 (inv_gt ht)
  have haa : valuation k (a : k) < valuation k ((a⁻¹ : kˣ) : k) := inv_gt ha
  have ht1 : SDom ![t, 1] := sdom2 (by simpa using ht)
  refine ⟨⟨?_, ?_⟩, fun b hb => ?_⟩
  · refine fin_of V htd haa hpq' hι (V.quaternionDoubleCosetIndicator t) (fun g hg => ⟨1, ?_⟩)
    have hm : g ∈ V.DC ![t, t⁻¹] := by
      by_contra hn
      exact hg (by simp [Lev.quaternionDoubleCosetIndicator, Glob.one, hn])
    simpa using hm
  · have h1H : ∀ u ∈ V.H, (1 : kˣ →* ℂˣ) u = 1 := fun _ _ => rfl
    have E := (orbZ k V 1 h1H ![t, t⁻¹] htd T p q hpq g₀ ι hι a a⁻¹ haa).2
    by_cases hat : a / t ∈ V.H
    · have hX : ∀ y : GL (Fin 2) k,
          V.quaternionDoubleCosetIndicator t (y⁻¹ * (g₀ * dg ![a, a⁻¹] * g₀⁻¹) * MonoidHom.id _ y) =
          V.fZ 1 ![t, t⁻¹] (y⁻¹ * (g₀ * dg ![a, a⁻¹] * g₀⁻¹) * MonoidHom.id _ y) := by
        intro y
        have hiff : y⁻¹ * (g₀ * dg ![a, a⁻¹] * g₀⁻¹) * MonoidHom.id _ y ∈ V.DC ![t, t⁻¹] ↔
            ∃ z : kˣ, (GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
              (y⁻¹ * (g₀ * dg ![a, a⁻¹] * g₀⁻¹) * MonoidHom.id _ y) ∈ V.DC ![t, t⁻¹] := by
          constructor
          · intro hm
            exact ⟨1, by simpa using hm⟩
          · rintro ⟨z, hz⟩
            obtain ⟨u, j, hj, rfl, -, -⟩ := key' V htd haa g₀ y hz
            have hr : dg ![a / t, (a / t)⁻¹] ∈ V.J 2 := by
              have hm : dg ![a / t, (a / t)⁻¹] ∈ V.TH 2 := by
                refine Subgroup.mem_map_of_mem _ ?_
                simp only [Subgroup.mem_pi, Set.mem_univ, true_implies]
                intro i
                fin_cases i
                · exact hat
                · exact inv_mem hat
              show _ ∈ (glIwa k 2).N ⊔ V.TH 2 ⊔ (glIwa k 2).Nm V.c
              exact Subgroup.mem_sup_left (Subgroup.mem_sup_right hm)
            refine ⟨j⁻¹, inv_mem hj, dg ![a / t, (a / t)⁻¹] * j, mul_mem hr hj, ?_⟩
            have hD : dg ![a, a⁻¹] = dg u * (dg ![t, t⁻¹] * dg ![a / t, (a / t)⁻¹]) * (dg u)⁻¹ := by
              simp only [dg, ← map_mul, ← map_inv]
              congr 1
              funext i
              fin_cases i
              · show a = u 0 * (t * (a / t)) * (u 0)⁻¹
                rw [mul_div_cancel, mul_inv_cancel_comm]
              · show a⁻¹ = u 1 * (t⁻¹ * (a / t)⁻¹) * (u 1)⁻¹
                rw [← mul_inv, mul_div_cancel, mul_inv_cancel_comm]
            rw [hD]
            simp only [MonoidHom.id_apply]
            group
        by_cases hm : y⁻¹ * (g₀ * dg ![a, a⁻¹] * g₀⁻¹) * MonoidHom.id _ y ∈ V.DC ![t, t⁻¹]
        · simp only [Lev.quaternionDoubleCosetIndicator, Lev.fZ, Glob.one]
          rw [if_pos hm, dif_pos (hiff.mp hm)]
          simp
        · simp only [Lev.quaternionDoubleCosetIndicator, Lev.fZ, Glob.one]
          rw [if_neg hm, dif_neg (mt hiff.mpr hm)]
      rw [orb_congr' ι _ _ _ _ hX, E]
      have hsq : a / a⁻¹ / (![t, t⁻¹] 0 / ![t, t⁻¹] 1) = (a / t) * (a / t) := by
        ext
        simp [Units.val_div_eq_div_val]
        field_simp
      rw [hsq, if_pos (mul_mem hat hat)]
      simp [Glob.one, hat]
    · have hX : ∀ y : GL (Fin 2) k,
          V.quaternionDoubleCosetIndicator t (y⁻¹ * (g₀ * dg ![a, a⁻¹] * g₀⁻¹) * MonoidHom.id _ y) =
          (fun _ => (0 : ℂ)) (y⁻¹ * (g₀ * dg ![a, a⁻¹] * g₀⁻¹) * MonoidHom.id _ y) := by
        intro y
        simp only [Lev.quaternionDoubleCosetIndicator, Glob.one]
        rw [if_neg]
        intro hm
        have hz : (GeneralLinearGroup.scalar (Fin 2) (1 : kˣ))⁻¹ *
            (y⁻¹ * (g₀ * dg ![a, a⁻¹] * g₀⁻¹) * MonoidHom.id _ y) ∈ V.DC ![t, t⁻¹] := by
          simpa using hm
        obtain ⟨u, j, hj, -, h0, -⟩ := key' V htd haa g₀ y hz
        apply hat
        simpa using h0
      rw [orb_congr' (f' := fun _ => (0 : ℂ)) ι _ _ _ _ hX, orb_zero']
      simp [Glob.one, hat]
  have h1a : 1 < valuation k ((a⁻¹ : kˣ) : k) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.mpr (by simp))).mpr ha
  have hvb : valuation k (b : k) = valuation k ((a⁻¹ : kˣ) : k) := by
    rw [hb]
    exact Valuation.map_add_eq_of_lt_right _ (by simpa using h1a)
  have habb : valuation k ((a * b : kˣ) : k) < valuation k (b : k) := by
    rw [Units.val_mul, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (by simp)) ha
  refine ⟨?_, ?_⟩
  · refine fin_of V ht1 habb hpq' hι (V.twistedCentralTestFunction χ t) (fun g hg => ?_)
    by_contra hn
    apply hg
    simp only [Lev.twistedCentralTestFunction, Lev.fZ]
    rw [dif_neg hn, mul_zero]
  · have hχH : ∀ u ∈ V.H, χ u = 1 := fun u hu => hχ u (V.H_le hu)
    have E := (orbZ k V χ hχH ![t, 1] ht1 T p q hpq g₀ ι hι (a * b) b habb).2
    have hfk : V.twistedCentralTestFunction χ t = fun g => (((χ t)⁻¹ : ℂˣ) : ℂ) * V.fZ χ ![t, 1] g := rfl
    rw [hfk, orb_smul', E]
    have hq : a * b / b / (![t, 1] 0 / ![t, 1] 1) = a / t := by simp
    rw [hq]
    by_cases hat : a / t ∈ V.H
    · rw [if_pos hat]
      have hvat : valuation k (a : k) = valuation k (t : k) := by
        have h1 : valuation k ((a / t : kˣ) : k) = 1 := V.H_le hat
        rw [Units.val_div_eq_div_val, map_div₀, div_eq_one_iff_eq (by simp)] at h1
        exact h1
      have htb : t * b ∈ Uo k := by
        show valuation k ((t * b : kˣ) : k) = 1
        rw [Units.val_mul, map_mul, hvb, ← hvat, Units.val_inv_eq_inv_val, map_inv₀,
          mul_inv_cancel₀ (by simp)]
      have hc : (χ t)⁻¹ * χ (![t, 1] 1 / b) = 1 := by
        have := hχ _ htb
        simp only [map_mul] at this
        show (χ t)⁻¹ * χ (1 / b) = 1
        rw [one_div, map_inv, ← mul_inv, this, inv_one]
      simp only [Glob.one, if_pos hat]
      rw [mul_left_comm, ← Units.val_mul, hc, Units.val_one]
    · simp [Glob.one, hat]
end UpperTheory.V.Z.Sym.Sig
