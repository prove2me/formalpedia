-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Gr34.mem_UC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:37:08.067561+00:00
-- url     : https://prove2.me/submissions/5828e44b-2bc0-455d-9ebe-d4d6a7173d6b

import Mathlib
import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_b5.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_Classical
import Definitions.hex_a7.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_LevelModule
import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_45.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwThetaEx
import Definitions.hex_2b.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkApply
import Definitions.hex_e7.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FixedSubgroup
import Definitions.hex_3a.hex_77.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FixPiIff
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
private theorem UpperTheory.Reformulated.B.Gr34.fix_pi_iff {ι : Type} [Finite ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)]
    {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (∀ i, G i) M)
    (K : ∀ i, Subgroup (G i)) (m : M) :
    (∀ k ∈ Subgroup.pi Set.univ K, ρ k m = m) ↔ ∀ j, ∀ k ∈ K j, ρ (Pi.mulSingle j k) m = m := by
  refine ⟨fun h j k hk => h _ fun i _ => ?_, fun h k hk => ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · simpa using hk
    · simp [Pi.mulSingle_eq_of_ne hij]
  · let H : Subgroup (∀ i, G i) :=
      { carrier := {g | ρ g m = m}
        one_mem' := by simp
        mul_mem' := fun {a b} (ha : ρ a m = m) (hb : ρ b m = m) => show ρ (a * b) m = m by simp [ha, hb]
        inv_mem' := fun {a} (ha : ρ a m = m) => show ρ a⁻¹ m = m by
          conv_lhs => rw [← ha, Representation.inv_self_apply] }
    exact Subgroup.pi_mem_of_mulSingle_mem (H := H) k fun i => h i _ (hk i trivial)
end

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Gr34
theorem _root_.solution :
    ∀ {L : Type} [inst : Field L] [inst_1 : @NumberField L inst] {n q : Nat} {w : Fin q → @UpperTheory.V.W.Plc L inst}
      {A M : Type} [inst_2 : CommRing A] [inst_3 : AddCommGroup M]
      [inst_4 :
        @_root_.Module A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
          (@AddCommGroup.toAddCommMonoid M inst_3)]
      (ρ :
        @Representation A (@UpperTheory.V.Hi.GV L inst inst_1 n (Fin q) w) M
          (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
          (@Pi.monoid (Fin q) (fun (v : Fin q) ↦ @UpperTheory.V.Hi.GLw L inst inst_1 n (w v)) fun (i : Fin q) ↦
            @Units.instMonoid
              (Matrix (Fin n) (Fin n)
                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                  (@NumberField.instCommRingRingOfIntegers L inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))
              (@Semiring.toMonoid
                (Matrix (Fin n) (Fin n)
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))
                (@Matrix.semiring (Fin n)
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                  (@DivisionSemiring.toSemiring
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                    (@Semifield.toDivisionSemiring
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                      (@Field.toSemifield
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))))
                  (Fin.fintype n) (instDecidableEqFin n))))
          (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
      (C :
        (j : Fin q) →
          @Subgroup
            (@Units
              (@IsLocalRing.ResidueField
                (↥(@Valuation.integer
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@ValuativeRel.ValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@DivisionRing.toRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toDivisionRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@ValuativeRel.valuation
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                (@Subring.toCommRing
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                  (@Field.toCommRing
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                  (@Valuation.integer
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@ValuativeRel.ValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@DivisionRing.toRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toDivisionRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@ValuativeRel.valuation
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                (@IsDiscreteValuationRing.toIsLocalRing
                  (↥(@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@Subring.toCommRing
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@Field.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                    (@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@Subring.instIsDomainSubtypeMem
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@DivisionRing.toRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toDivisionRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@instIsDomain
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toSemifield
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                    (@UniformSpace.toTopologicalSpace
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                        (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                    (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
              (@Semiring.toMonoid
                (@IsLocalRing.ResidueField
                  (↥(@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@Subring.toCommRing
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@Field.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                    (@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@IsDiscreteValuationRing.toIsLocalRing
                    (↥(@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@Subring.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                      (@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@Subring.instIsDomainSubtypeMem
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@instIsDomain
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toSemifield
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                      (@UniformSpace.toTopologicalSpace
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                          (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                      (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                (@DivisionSemiring.toSemiring
                  (@IsLocalRing.ResidueField
                    (↥(@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@Subring.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                      (@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@IsDiscreteValuationRing.toIsLocalRing
                      (↥(@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@Subring.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                        (@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@Subring.instIsDomainSubtypeMem
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@instIsDomain
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toSemifield
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                        (@UniformSpace.toTopologicalSpace
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                            (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                        (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                  (@Semifield.toDivisionSemiring
                    (@IsLocalRing.ResidueField
                      (↥(@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@Subring.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                        (@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@IsDiscreteValuationRing.toIsLocalRing
                        (↥(@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.instIsDomainSubtypeMem
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@instIsDomain
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toSemifield
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                          (@UniformSpace.toTopologicalSpace
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                    (@Field.toSemifield
                      (@IsLocalRing.ResidueField
                        (↥(@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@IsDiscreteValuationRing.toIsLocalRing
                          (↥(@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toCommRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.instIsDomainSubtypeMem
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@instIsDomain
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toSemifield
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                            (@UniformSpace.toTopologicalSpace
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                      (@IsLocalRing.ResidueField.field
                        (↥(@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@IsDiscreteValuationRing.toIsLocalRing
                          (↥(@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toCommRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.instIsDomainSubtypeMem
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@instIsDomain
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toSemifield
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                            (@UniformSpace.toTopologicalSpace
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j))))))))))
            (@Units.instGroup
              (@IsLocalRing.ResidueField
                (↥(@Valuation.integer
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@ValuativeRel.ValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@DivisionRing.toRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toDivisionRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@ValuativeRel.valuation
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                (@Subring.toCommRing
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                  (@Field.toCommRing
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                  (@Valuation.integer
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@ValuativeRel.ValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@DivisionRing.toRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toDivisionRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Ring.toSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                    (@ValuativeRel.valuation
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                (@IsDiscreteValuationRing.toIsLocalRing
                  (↥(@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@Subring.toCommRing
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@Field.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                    (@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@Subring.instIsDomainSubtypeMem
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@DivisionRing.toRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toDivisionRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@instIsDomain
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toSemifield
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                    (@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                    (@UniformSpace.toTopologicalSpace
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                        (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                    (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
              (@Semiring.toMonoid
                (@IsLocalRing.ResidueField
                  (↥(@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@Subring.toCommRing
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@Field.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                    (@Valuation.integer
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@ValuativeRel.ValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Ring.toSemiring
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                      (@ValuativeRel.valuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                  (@IsDiscreteValuationRing.toIsLocalRing
                    (↥(@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@Subring.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                      (@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@Subring.instIsDomainSubtypeMem
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@DivisionRing.toRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toDivisionRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@instIsDomain
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toSemifield
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                      (@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                      (@UniformSpace.toTopologicalSpace
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                          (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                      (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                (@DivisionSemiring.toSemiring
                  (@IsLocalRing.ResidueField
                    (↥(@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@Subring.toCommRing
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Field.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                      (@Valuation.integer
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@ValuativeRel.ValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Ring.toSemiring
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                        (@ValuativeRel.valuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                    (@IsDiscreteValuationRing.toIsLocalRing
                      (↥(@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@Subring.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                        (@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@Subring.instIsDomainSubtypeMem
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@DivisionRing.toRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toDivisionRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@instIsDomain
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toSemifield
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                        (@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                        (@UniformSpace.toTopologicalSpace
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                            (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                        (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                  (@Semifield.toDivisionSemiring
                    (@IsLocalRing.ResidueField
                      (↥(@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@Subring.toCommRing
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                        (@Valuation.integer
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@ValuativeRel.ValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Ring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                          (@ValuativeRel.valuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                      (@IsDiscreteValuationRing.toIsLocalRing
                        (↥(@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.instIsDomainSubtypeMem
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@DivisionRing.toRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toDivisionRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@instIsDomain
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toSemifield
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                          (@UniformSpace.toTopologicalSpace
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                    (@Field.toSemifield
                      (@IsLocalRing.ResidueField
                        (↥(@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@IsDiscreteValuationRing.toIsLocalRing
                          (↥(@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toCommRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.instIsDomainSubtypeMem
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@instIsDomain
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toSemifield
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                            (@UniformSpace.toTopologicalSpace
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))
                      (@IsLocalRing.ResidueField.field
                        (↥(@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@Subring.toCommRing
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@Field.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Valuation.integer
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@ValuativeRel.ValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Ring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                            (@ValuativeRel.valuation
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                        (@IsDiscreteValuationRing.toIsLocalRing
                          (↥(@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.toCommRing
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@Field.toCommRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@Subring.instIsDomainSubtypeMem
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@DivisionRing.toRing
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toDivisionRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@instIsDomain
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@Field.toSemifield
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                  (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                            (@Valuation.integer
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@ValuativeRel.ValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@DivisionRing.toRing
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Field.toDivisionRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                              (@ValuativeRel.instLinearOrderedCommGroupWithZeroValueGroupWithZero
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Ring.toSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@DivisionRing.toRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@Field.toDivisionRing
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                        (@NumberField.RingOfIntegers L inst)
                                        (@NumberField.instCommRingRingOfIntegers L inst)
                                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))
                              (@ValuativeRel.valuation
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@DivisionRing.toRing
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toDivisionRing
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))))
                                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j)))))
                          (@IsNonarchimedeanLocalField.instIsDiscreteValuationRingSubtypeMemSubringIntegerValueGroupWithZeroValuation
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                              (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                            (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                            (@UniformSpace.toTopologicalSpace
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace
                                (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)))))))))))
      (m : M),
      Iff
        (@Membership.mem M
          (@Submodule A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
            (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
          (@SetLike.instMembership
            (@Submodule A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
            M
            (@Submodule.setLike A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))
          (@UpperTheory.V.Hi.fixd A (@UpperTheory.V.Hi.GV L inst inst_1 n (Fin q) w) M inst_2
            (@Pi.group (Fin q) (fun (v : Fin q) ↦ @UpperTheory.V.Hi.GLw L inst inst_1 n (w v)) fun (i : Fin q) ↦
              @Units.instGroup
                (Matrix (Fin n) (Fin n)
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))
                (@Semiring.toMonoid
                  (Matrix (Fin n) (Fin n)
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))
                  (@Matrix.semiring (Fin n)
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                    (@DivisionSemiring.toSemiring
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                      (@Semifield.toDivisionSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                        (@Field.toSemifield
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))))
                    (Fin.fintype n) (instDecidableEqFin n))))
            inst_3 inst_4 ρ (@UpperTheory.V.Pa.Lev.UC L inst inst_1 q n w C))
          m)
        (∀ (j : Fin q),
          @Membership.mem M
            (@Submodule A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
            (@SetLike.instMembership
              (@Submodule A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
              M
              (@Submodule.setLike A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))
            (@UpperTheory.V.Hi.fixd A (@UpperTheory.V.Hi.GLw L inst inst_1 n (w j)) M inst_2
              (@Units.instGroup
                (Matrix (Fin n) (Fin n)
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                (@Semiring.toMonoid
                  (Matrix (Fin n) (Fin n)
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                  (@Matrix.semiring (Fin n)
                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                      (@NumberField.instCommRingRingOfIntegers L inst)
                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                    (@DivisionSemiring.toSemiring
                      (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                        (@NumberField.instCommRingRingOfIntegers L inst)
                        (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                        (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                        (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                      (@Semifield.toDivisionSemiring
                        (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                          (@NumberField.instCommRingRingOfIntegers L inst)
                          (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                          (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                          (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                        (@Field.toSemifield
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                    (Fin.fintype n) (instDecidableEqFin n))))
              inst_3 inst_4
              (@MonoidHom.comp (@UpperTheory.V.Hi.GLw L inst inst_1 n (w j)) (@UpperTheory.V.Hi.GV L inst inst_1 n (Fin q) w)
                (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                  (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                  (@RingHom.id A
                    (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))))
                  M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                (@MulOneClass.toMulOne (@UpperTheory.V.Hi.GLw L inst inst_1 n (w j))
                  (@Monoid.toMulOneClass (@UpperTheory.V.Hi.GLw L inst inst_1 n (w j))
                    (@DivInvMonoid.toMonoid (@UpperTheory.V.Hi.GLw L inst inst_1 n (w j))
                      (@Group.toDivInvMonoid (@UpperTheory.V.Hi.GLw L inst inst_1 n (w j))
                        (@Units.instGroup
                          (Matrix (Fin n) (Fin n)
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                          (@Semiring.toMonoid
                            (Matrix (Fin n) (Fin n)
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                            (@Matrix.semiring (Fin n)
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                              (@DivisionSemiring.toSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                (@Semifield.toDivisionSemiring
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                  (@Field.toSemifield
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                      (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                                    (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                      (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                      (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                      (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                      (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))))
                              (Fin.fintype n) (instDecidableEqFin n))))))))
                (@MulOneClass.toMulOne (@UpperTheory.V.Hi.GV L inst inst_1 n (Fin q) w)
                  (@Monoid.toMulOneClass (@UpperTheory.V.Hi.GV L inst inst_1 n (Fin q) w)
                    (@Pi.monoid (Fin q) (fun (v : Fin q) ↦ @UpperTheory.V.Hi.GLw L inst inst_1 n (w v)) fun (i : Fin q) ↦
                      @Units.instMonoid
                        (Matrix (Fin n) (Fin n)
                          (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                            (@NumberField.instCommRingRingOfIntegers L inst)
                            (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                            (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                            (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))
                        (@Semiring.toMonoid
                          (Matrix (Fin n) (Fin n)
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))
                          (@Matrix.semiring (Fin n)
                            (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                              (@NumberField.instCommRingRingOfIntegers L inst)
                              (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                              (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                              (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                            (@DivisionSemiring.toSemiring
                              (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                (@NumberField.instCommRingRingOfIntegers L inst)
                                (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                              (@Semifield.toDivisionSemiring
                                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                  (@NumberField.instCommRingRingOfIntegers L inst)
                                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                                (@Field.toSemifield
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                                    (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i))
                                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
                                    (@NumberField.RingOfIntegers L inst) (@NumberField.instCommRingRingOfIntegers L inst)
                                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w i)))))
                            (Fin.fintype n) (instDecidableEqFin n))))))
                (@MulOneClass.toMulOne
                  (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                    (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                    (@RingHom.id A
                      (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))))
                    M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                  (@MulZeroOneClass.toMulOneClass
                    (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                      (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                      (@RingHom.id A
                        (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                    (@instMulZeroOneClassOfSemiring
                      (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                        (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                        (@RingHom.id A
                          (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                      (@Module.End.instSemiring A M (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_2))
                        (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))
                ρ (@UpperTheory.V.Pa.atJ L inst inst_1 n q w j))
              (@UpperTheory.V.AlgebraTools.iwC
                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                  (@NumberField.instCommRingRingOfIntegers L inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField (@NumberField.RingOfIntegers L inst)
                  (@NumberField.instCommRingRingOfIntegers L inst)
                  (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                  (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                  (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                (@GlobalTheory.LocalData.complRel L inst inst_1 (w j))
                (@UniformSpace.toTopologicalSpace
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j))
                  (@IsDedekindDomain.HeightOneSpectrum.adicCompletion.instUniformSpace (@NumberField.RingOfIntegers L inst)
                    (@NumberField.instCommRingRingOfIntegers L inst)
                    (@NumberField.RingOfIntegers.instIsDedekindDomain L inst inst_1) L inst
                    (@NumberField.RingOfIntegers.instAlgebra_1 L inst)
                    (@NumberField.RingOfIntegers.instIsFractionRing L inst inst_1) (w j)))
                (@GlobalTheory.LocalData.isLocalField L inst inst_1 (w j)) n (C j)))
            m) := by
  intro L _ _ n q w A M _ _ _ ρ C m
  show m ∈ UpperTheory.Reformulated.B.SubgroupFixedSubmodule.fixd _ _ ↔ ∀ j, m ∈ UpperTheory.Reformulated.B.SubgroupFixedSubmodule.fixd _ _
  exact UpperTheory.Reformulated.B.Gr34.fix_pi_iff (G := fun j => UpperTheory.V.Hi.GLw n (w j)) ρ _ m
end UpperTheory.Reformulated.B.Gr34
