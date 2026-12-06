-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.eD_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:24:20.24731+00:00
-- url     : https://prove2.me/submissions/e5865f6e-4fcf-44de-af9c-27eb8da6d82c

import Definitions.hex_7a.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_HodgeTateFromSandwich
import Definitions.hex_0d.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_IsIntegralLf
import Theorems.hex_80.hex_fb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_congr
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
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
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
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
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range
import Theorems.hex_35.hex_a6.Thm_GlobalTheory_MemLoc_PhiImage_alg_tower
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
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
import Theorems.hex_e4.hex_8c.Thm_UpperTheory_V_Hi_GlAx_bd_zero
import Theorems.hex_5c.hex_57.Thm_UpperTheory_V_Hi_GlAx_mem_KO
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
namespace UpperTheory.V.Z.Sym.Sig
section Alg
variable {K : Type} [Field K] {Δ s : K}
private theorem proj_apply (hs : s * s = Δ) (x : Lsq K Δ) : proj hs x = x.re + s * x.im := rfl
private theorem proj_star (hs : s * s = Δ) (x : Lsq K Δ) : proj hs (star x) = x.re - s * x.im := by
  simp [proj_apply]; ring
private theorem proj_lf (hs : s * s = Δ) (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (p q : K) : proj hs (lf s Δ p q) = p := by
  rw [proj_apply]
  show (p + q) / 2 + s * ((p - q) / (2 * s)) = p
  field_simp
  ring
private theorem eq_lf (hs : s * s = Δ) (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (x : Lsq K Δ) :
    x = lf s Δ (proj hs x) (proj hs (star x)) := by
  rw [proj_star, proj_apply]
  refine QuadraticAlgebra.ext_iff.2 ⟨?_, ?_⟩
  · show x.re = (x.re + s * x.im + (x.re - s * x.im)) / 2
    field_simp
    ring
  · show x.im = (x.re + s * x.im - (x.re - s * x.im)) / (2 * s)
    field_simp
    ring
private theorem lf_add (hs : s * s = Δ) (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (a b c d : K) :
    lf s Δ a b + lf s Δ c d = lf s Δ (a + c) (b + d) := by
  refine QuadraticAlgebra.ext_iff.2 ⟨?_, ?_⟩
  · show (a + b) / 2 + (c + d) / 2 = (a + c + (b + d)) / 2
    ring
  · show (a - b) / (2 * s) + (c - d) / (2 * s) = (a + c - (b + d)) / (2 * s)
    ring
private theorem trace_gm (hs : s * s = Δ) (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (h : Matrix (Fin 2) (Fin 2) K) :
    (gm s Δ h).trace = algebraMap K _ h.trace := by
  rw [gm, trace_fin_two_of, lf_add hs h2 h0, trace_fin_two, ← lf_self h2]
  congr 1
  ring
private theorem eD_apply (hs : s * s = Δ) (g : DX Δ) (i j : Fin 2) :
    (eD hs g).val i j = proj hs ((g : GL (Fin 2) (Lsq K Δ)).val i j) := rfl
private theorem val_eq_gm (hs : s * s = Δ) (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (g : DX Δ) :
    (g : GL (Fin 2) (Lsq K Δ)).val = gm s Δ (eD hs g).val := by
  obtain ⟨e00, e01, e10, e11⟩ := (mem_DX _).1 g.2
  set M := (g : GL (Fin 2) (Lsq K Δ)).val with hM
  have k := fun x => eq_lf hs h2 h0 x
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · show M 0 0 = lf s Δ (proj hs (M 0 0)) (proj hs (M 1 1))
    rw [← e00]
    exact k _
  · show M 0 1 = lf s Δ (proj hs (M 0 1)) (-proj hs (M 1 0))
    rw [← map_neg, ← e01]
    exact k _
  · show M 1 0 = lf s Δ (proj hs (M 1 0)) (-proj hs (M 0 1))
    rw [← map_neg, ← e10]
    exact k _
  · show M 1 1 = lf s Δ (proj hs (M 1 1)) (proj hs (M 0 0))
    rw [← e11]
    exact k _
private theorem eD_gG (hs : s * s = Δ) (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (h : GL (Fin 2) K) : eD hs (gG hs h2 h0 h) = h := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [eD_apply]
  fin_cases i <;> fin_cases j <;> exact proj_lf hs h2 h0 _ _
private theorem eD_bij (hs : s * s = Δ) (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) : Function.Bijective (eD hs) :=
  ⟨fun a b e => Subtype.ext (Units.ext (by rw [val_eq_gm hs h2 h0 a, val_eq_gm hs h2 h0 b, e])),
    fun h => ⟨gG hs h2 h0 h, eD_gG hs h2 h0 h⟩⟩
private theorem proj_alg (hs : s * s = Δ) (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (z : K) : proj hs (algebraMap K (Lsq K Δ) z) = z := by
  rw [proj_apply]
  simp
private theorem isScal_iff (hs : s * s = Δ) (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (z : Kˣ) (g : DX Δ) :
    IsScal z g ↔ eD hs g = GeneralLinearGroup.scalar (Fin 2) z := by
  have hgm : gm s Δ (Matrix.scalar (Fin 2) (z : K)) = Matrix.scalar (Fin 2) (algebraMap K (Lsq K Δ) (z : K)) := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [gm, lf_self h2]
  have inj : ∀ A B : Matrix (Fin 2) (Fin 2) K, gm s Δ A = gm s Δ B → A = B := by
    intro A B h
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · simpa [gm, proj_lf hs h2 h0] using congrArg (fun M => proj hs (M 0 0)) h
    · simpa [gm, proj_lf hs h2 h0] using congrArg (fun M => proj hs (M 0 1)) h
    · simpa [gm, proj_lf hs h2 h0] using congrArg (fun M => proj hs (M 1 0)) h
    · simpa [gm, proj_lf hs h2 h0] using congrArg (fun M => proj hs (M 1 1)) h
  have hv : ((GeneralLinearGroup.scalar (Fin 2) z : GL (Fin 2) K) : Matrix _ _ _) = Matrix.scalar (Fin 2) (z : K) := by
    simp
  show ((g : GL (Fin 2) (Lsq K Δ)) : Matrix _ _ _) = Matrix.scalar (Fin 2) (algebraMap K (Lsq K Δ) (z : K)) ↔ _
  rw [val_eq_gm hs h2 h0 g, Units.ext_iff, ← hgm, hv]
  exact ⟨inj _ _, fun h => by rw [h]⟩
private theorem comap_scalar (hs : s * s = Δ) (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) :
    (GeneralLinearGroup.scalar (Fin 2) : Kˣ →* GL (Fin 2) K).range.comap (eD hs) = ZD Δ := by
  ext g
  rw [Subgroup.mem_comap, MonoidHom.mem_range, ZD, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  refine exists_congr fun z => ?_
  rw [eq_comm, ← isScal_iff hs h2 h0]
  show ((g : GL (Fin 2) (Lsq K Δ)) : Matrix _ _ _) = Matrix.scalar (Fin 2) (algebraMap K (Lsq K Δ) (z : K)) ↔ _
  rw [Units.ext_iff, eq_comm]
  simp
end Alg
section Loc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {O : Type} [CommRing O] [Algebra O k] {Δ s : k}
private theorem ints (hO : IsInts k O) : Valuation.Integers (valuation k) O :=
  ⟨hO.inj, fun x => (hO.range _).1 ⟨x, rfl⟩, fun x hx => (hO.range x).2 hx⟩
private theorem alg_tower (x : O) : algebraMap O (Lsq k Δ) x = algebraMap k (Lsq k Δ) (algebraMap O k x) := by
  exact IsScalarTower.algebraMap_apply O k _ x
private theorem isIntegral_lf (hO : IsInts k O) (hs : s * s = Δ) (h2 : (2 : k) ≠ 0) (h0 : s ≠ 0) {p q : k}
    (hp : valuation k p ≤ 1) (hq : valuation k q ≤ 1) : IsIntegral O (lf s Δ p q) := by
  obtain ⟨a, ha⟩ := (hO.range (p + q)).2 ((valuation k).map_add_le hp hq)
  obtain ⟨b, hb⟩ := (hO.range (p * q)).2 (by rw [map_mul]; exact mul_le_one' hp hq)
  have e : lf s Δ p q ^ 2 - algebraMap k (Lsq k Δ) (p + q) * lf s Δ p q + algebraMap k (Lsq k Δ) (p * q) = 0 := by
    rw [← lf_self (s := s) h2, ← lf_self (s := s) h2, sq, lf_mul hs h2 h0, lf_mul hs h2 h0,
      lf_sub hs h2 h0, lf_add hs h2 h0]
    rw [show p * p - (p + q) * p + p * q = 0 by ring, show q * q - (p + q) * q + p * q = 0 by ring, lf_self h2, map_zero]
  refine ⟨Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b, by monicity!, ?_⟩
  rw [← Polynomial.aeval_def]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [alg_tower a, alg_tower b, ha, hb]
  exact e
private theorem int_of_KO (hO : IsInts k O) (hs : s * s = Δ) (h2 : (2 : k) ≠ 0) (h0 : s ≠ 0) (g : DX Δ)
    (hg : eD hs g ∈ KO k (Fin 2)) (i j : Fin 2) : IsIntegral O ((g : GL (Fin 2) (Lsq k Δ)).val i j) := by
  have hb := GlAx.bd_zero.1 (GlAx.mem_KO.1 hg).1
  have hv : ∀ a b, valuation k ((eD hs g : GL (Fin 2) k) a b) ≤ 1 := fun a b => hb a b
  have hn : ∀ a b, valuation k (-(eD hs g : GL (Fin 2) k) a b) ≤ 1 := fun a b => by
    rw [Valuation.map_neg]
    exact hv a b
  rw [val_eq_gm hs h2 h0 g]
  fin_cases i <;> fin_cases j
  · exact isIntegral_lf hO hs h2 h0 (hv 0 0) (hv 1 1)
  · exact isIntegral_lf hO hs h2 h0 (hv 0 1) (hn 1 0)
  · exact isIntegral_lf hO hs h2 h0 (hv 1 0) (hn 0 1)
  · exact isIntegral_lf hO hs h2 h0 (hv 1 1) (hv 0 0)
private theorem comap_KO (hO : IsInts k O) (hs : s * s = Δ) (h2 : (2 : k) ≠ 0) (h0 : s ≠ 0) :
    (KO k (Fin 2)).comap (eD hs) = KD Δ O := by
  have key : ∀ x : Lsq k Δ, IsIntegral O x → valuation k (proj hs x) ≤ 1 := fun x hx =>
    (ints hO).mem_of_integral (IsIntegral.map_of_comp_eq (RingHom.id O) (proj hs)
      (RingHom.ext fun y => by
        show algebraMap O k y = proj hs (algebraMap O (Lsq k Δ) y)
        rw [alg_tower y, proj_alg hs h2 h0]) hx)
  ext g
  rw [Subgroup.mem_comap, KD, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  constructor
  · intro hg
    have hg' : eD hs g⁻¹ ∈ KO k (Fin 2) := by
      rw [map_inv]
      exact inv_mem hg
    have I1 := int_of_KO hO hs h2 h0 g hg
    have I2 := int_of_KO hO hs h2 h0 g⁻¹ hg'
    let f : integralClosure O (Lsq k Δ) →+* Lsq k Δ := ((integralClosure O (Lsq k Δ)).val : _ →+* _)
    let A : Matrix (Fin 2) (Fin 2) (integralClosure O (Lsq k Δ)) := fun i j => ⟨_, I1 i j⟩
    let B : Matrix (Fin 2) (Fin 2) (integralClosure O (Lsq k Δ)) := fun i j => ⟨_, I2 i j⟩
    have hA : A.map f = (g : GL (Fin 2) (Lsq k Δ)).val := Matrix.ext fun _ _ => rfl
    have hB : B.map f = ((g⁻¹ : DX Δ) : GL (Fin 2) (Lsq k Δ)).val := Matrix.ext fun _ _ => rfl
    have finj : Function.Injective (fun M : Matrix (Fin 2) (Fin 2) (integralClosure O (Lsq k Δ)) => M.map f) :=
      Matrix.map_injective fun a b hab => Subtype.ext hab
    have hAB : A * B = 1 := finj (by
      simp only
      rw [Matrix.map_mul, hA, hB, Matrix.map_one f (map_zero f) (map_one f), Subgroup.coe_inv, Units.mul_inv])
    have hBA : B * A = 1 := finj (by
      simp only
      rw [Matrix.map_mul, hA, hB, Matrix.map_one f (map_zero f) (map_one f), Subgroup.coe_inv, Units.inv_mul])
    exact ⟨⟨A, B, hAB, hBA⟩, Units.ext hA⟩
  · rintro ⟨h, hh⟩
    have hI : ∀ i j, IsIntegral O ((g : GL (Fin 2) (Lsq k Δ)).val i j) := fun i j => by
      rw [← hh]
      exact (h.val i j).2
    have hI' : ∀ i j, IsIntegral O (((g⁻¹ : DX Δ) : GL (Fin 2) (Lsq k Δ)).val i j) := fun i j => by
      rw [Subgroup.coe_inv, ← hh, ← map_inv]
      exact ((h⁻¹).val i j).2
    rw [GlAx.mem_KO, GlAx.bd_zero, GlAx.bd_zero]
    refine ⟨fun i j => key _ (hI i j), fun i j => ?_⟩
    rw [← map_inv]
    exact key _ (hI' i j)
end Loc
end UpperTheory.V.Z.Sym.Sig
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
namespace UpperTheory.V.Z.Sym.Sig
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Sig.ED := by
  intro k _ _ _ _ O _ _ hO h2 Δ s hs h0
  refine ⟨eD_bij hs h2 h0, comap_KO hO hs h2 h0, comap_scalar hs h2 h0, isScal_iff hs h2 h0, fun g => ?_, fun V => ?_⟩
  · show ((g : GL (Fin 2) (Lsq k Δ)).val).det = _ ∧ ((g : GL (Fin 2) (Lsq k Δ)).val).trace = _
    rw [val_eq_gm hs h2 h0 g]
    exact ⟨det_gm hs h2 h0 _, trace_gm hs h2 h0 _⟩
  · rw [Lev.ZJ, ← Subgroup.comap_sup_eq _ _ _ (eD_bij hs h2 h0).2, comap_scalar hs h2 h0]
end UpperTheory.V.Z.Sym.Sig
