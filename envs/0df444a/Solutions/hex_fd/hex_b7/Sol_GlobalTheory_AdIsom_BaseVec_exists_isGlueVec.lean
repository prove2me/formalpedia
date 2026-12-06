-- Prove2me | solution 1 for GlobalTheory.AdIsom.BaseVec.exists_isGlueVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:46:50.265059+00:00
-- url     : https://prove2.me/submissions/15569354-4c6e-41b8-a6e7-0f58a788087e

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_19.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsAdelicGlueVectorOfGlueBaseData
import Theorems.hex_1e.hex_83.Thm_GlobalTheory_AdIsom_BaseVec_local_dual
import Theorems.hex_57.hex_c7.Thm_GlobalTheory_AdIsom_BaseVec_finite_over
import Theorems.hex_c4.hex_39.Thm_GlobalTheory_AdIsom_BaseVec_idem_mul_hA
import Theorems.hex_a9.hex_53.Thm_GlobalTheory_AdIsom_BaseVec_inCmp_idem
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_cb.hex_bd.Thm_GlobalTheory_AdIsom_T_mem_iff
import Theorems.hex_4f.hex_7c.Thm_GlobalTheory_AdIsom_Tu_ne_zero
import Theorems.hex_8d.hex_6a.Thm_GlobalTheory_AdIsom_add_mem_hat
import Theorems.hex_49.hex_3e.Thm_GlobalTheory_AdIsom_cjA_cjA
import Theorems.hex_9f.hex_58.Thm_GlobalTheory_AdIsom_cjA_hA
import Theorems.hex_1c.hex_ae.Thm_GlobalTheory_AdIsom_cjA_idem
import Theorems.hex_37.hex_18.Thm_GlobalTheory_AdIsom_cjA_inc
import Theorems.hex_27.hex_66.Thm_GlobalTheory_AdIsom_cjA_mem
import Theorems.hex_b2.hex_1c.Thm_GlobalTheory_AdIsom_exists_mul_eq_idem
import Theorems.hex_e8.hex_6e.Thm_GlobalTheory_AdIsom_hA_smul_left
import Theorems.hex_11.hex_62.Thm_GlobalTheory_AdIsom_hA_smul_right
import Theorems.hex_ec.hex_84.Thm_GlobalTheory_AdIsom_hA_sub_right
import Theorems.hex_cf.hex_7d.Thm_GlobalTheory_AdIsom_idem_mem
import Theorems.hex_70.hex_b0.Thm_GlobalTheory_AdIsom_idem_mul_inv_mem_iff
import Theorems.hex_29.hex_a4.Thm_GlobalTheory_AdIsom_idem_mul_ne
import Theorems.hex_93.hex_15.Thm_GlobalTheory_AdIsom_idem_mul_self
import Theorems.hex_c2.hex_f9.Thm_GlobalTheory_AdIsom_inc_mem_iff
import Theorems.hex_9a.hex_30.Thm_GlobalTheory_AdIsom_isPlIdem_idem
import Theorems.hex_b5.hex_1d.Thm_GlobalTheory_AdIsom_mem_OA_iff_idem
import Theorems.hex_8f.hex_0d.Thm_GlobalTheory_AdIsom_mem_hat_dualL_iff
import Theorems.hex_1c.hex_ad.Thm_GlobalTheory_AdIsom_mem_hat_of_bidual
import Theorems.hex_9a.hex_77.Thm_GlobalTheory_AdIsom_mem_hat_of_idem
import Theorems.hex_83.hex_97.Thm_GlobalTheory_AdIsom_pi_notMem_cP
import Theorems.hex_98.hex_16.Thm_GlobalTheory_AdIsom_zero_mem_hat
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_84.hex_4f.Thm_GlobalTheory_HeckeVal_inc_mem_iff
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_a9.hex_57.Thm_GlobalTheory_StdFrames_cP_cP
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP)
namespace GlobalTheory.AdIsom.BaseVec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
private theorem idem_smul_sum_eq_ite {D : D7} {M : Type*} [AddCommGroup M] [Module (EAf D) M] [DecidableEq (Pl D.host.E)]
    (s : Finset (Pl D.host.E)) (p q : Pl D.host.E → M) (hp : ∀ w ∈ s, idem w • p w = p w)
    (hq : ∀ w ∈ s, idem (cP w) • q w = q w) (v : Pl D.host.E) :
    idem v • ∑ w ∈ s, (p w + q w) = (if v ∈ s then p v else 0) + (if cP v ∈ s then q (cP v) else 0) := by
  rw [Finset.smul_sum]
  simp_rw [smul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_congr rfl (g := fun w => if w = v then p w else 0), Finset.sum_ite_eq']
    intro w hw
    split_ifs with h
    · subst h; exact hp w hw
    · rw [← hp w hw, smul_smul, idem_mul_ne (fun e => h e.symm), zero_smul]
  · rw [Finset.sum_congr rfl (g := fun w => if w = cP v then q w else 0), Finset.sum_ite_eq']
    intro w hw
    split_ifs with h
    · rw [show v = cP w by rw [h, cP_cP]]; exact hq w hw
    · rw [← hq w hw, smul_smul, idem_mul_ne (fun e => h (by rw [e, cP_cP])), zero_smul]
end GlobalTheory.AdIsom.BaseVec
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP)
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.BaseVec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 800000
namespace GlobalTheory.AdIsom.BaseVec
theorem _root_.solution (D : D7) (u : D.what₂.Word) (π : 𝓞 D.host.E) (hπ : IsPi u π) (X : HSp D) (L₀ : Lat X)
    (f₀ : Pl D.host.E → Fin X.rank → EAf D) (H : IsBasePair X u π L₀ f₀) :
    ∃ f, IsGlueVec X u L₀ f ∧ ∀ w : Pl D.host.E, π ∈ w.asIdeal → idem w • f = f₀ w := by
  classical
  have hTO : inc D (Tu D u) ∈ OA D :=
    (inc_mem_iff _).mpr ⟨(((D.mem u).A.T : ℕ) : 𝓞 D.host.E), by simp [Tu]⟩
  have hσT : cjA D (inc D (Tu D u)) = inc D (Tu D u) := by rw [cjA_inc]; simp [Tu]
  have hσTi : cjA D (inc D (Tu D u)⁻¹) = inc D (Tu D u)⁻¹ := by rw [cjA_inc]; simp [Tu]
  have hTTi : inc D (Tu D u) * inc D (Tu D u)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (Tu_ne_zero u), map_one]
  have hA0' : ∀ x, hA X x 0 = 0 := fun x => by simpa using hA_smul_right X 0 x 0
  have HB := fun w (hw : π ∈ w.asIdeal) => H.2.2 w (idem w) (isPlIdem_idem w) hw
  have hloc : ∀ w : Pl D.host.E, π ∈ w.asIdeal → ∃ g, cjA D (idem w) • g = g ∧
      inc D (Tu D u) • g ∈ hat L₀ ∧ (∀ x ∈ hat L₀, hA X x g ∈ OA D) ∧
      hA X (f₀ w) g = idem w * inc D (Tu D u)⁻¹ ∧
      (∀ y, (∀ x ∈ hat L₀, hA X x y ∈ OA D) → ∃ a ∈ OA D, idem w • y - a • f₀ w ∈ hat L₀) ∧
      ∀ y, (∀ x ∈ hat L₀, hA X x y ∈ OA D) → ∃ a ∈ OA D, cjA D (idem w) • y - a • g ∈ hat L₀ := by
    intro w hw
    obtain ⟨hf, hTf, hfN, hiff⟩ := HB w hw
    exact local_dual (OA D) (cjA D) cjA_cjA (fun a ha => cjA_mem ha) (hA X) (hA_smul_left X)
      (hA_smul_right X) (hA_sub_right X) (cjA_hA X) (hat L₀) (fun x hx => mem_hat_of_bidual H.1 hx)
      (idem_mem w) (idem_mul_self w) hTO hσT hTTi (fun a ha h => exists_mul_eq_idem u w ha h) hf hTf hfN
      (fun y h1 h2 h3 => ((hiff y).mpr ⟨h1, fun x hx => h2 x hx.1, h3⟩).1)
  choose! g hg using hloc
  have hSf : {w : Pl D.host.E | π ∈ w.asIdeal}.Finite :=
    (finite_over u).subset (fun w hw => (T_mem_iff hπ w).mpr (Or.inl hw))
  have hmem : ∀ w, w ∈ hSf.toFinset ↔ π ∈ w.asIdeal := fun w => by
    rw [Set.Finite.mem_toFinset]; exact Iff.rfl
  have hgw : ∀ w, π ∈ w.asIdeal → idem (cP w) • g w = g w := fun w hw => by
    rw [← cjA_idem]; exact (hg w hw).1
  have hcomp := fun v => idem_smul_sum_eq_ite hSf.toFinset f₀ g (fun w hw => (HB w ((hmem w).mp hw)).1)
    (fun w hw => hgw w ((hmem w).mp hw)) v
  have hnot : ∀ v, π ∈ (cP v).asIdeal → π ∉ v.asIdeal := fun v h => by
    have := pi_notMem_cP hπ h
    rwa [cP_cP] at this
  have compS : ∀ v, π ∈ v.asIdeal → idem v • ∑ w ∈ hSf.toFinset, (f₀ w + g w) = f₀ v := fun v hv => by
    rw [hcomp, if_pos ((hmem v).mpr hv), if_neg (fun h => pi_notMem_cP hπ hv ((hmem _).mp h)), add_zero]
  have compC : ∀ v, π ∈ (cP v).asIdeal → idem v • ∑ w ∈ hSf.toFinset, (f₀ w + g w) = g (cP v) :=
    fun v hv => by
      rw [hcomp, if_neg (fun h => hnot v hv ((hmem v).mp h)), if_pos ((hmem _).mpr hv), zero_add]
  have comp0 : ∀ v, π ∉ v.asIdeal → π ∉ (cP v).asIdeal →
      idem v • ∑ w ∈ hSf.toFinset, (f₀ w + g w) = 0 := fun v h1 h2 => by
    rw [hcomp, if_neg (fun h => h1 ((hmem v).mp h)), if_neg (fun h => h2 ((hmem _).mp h)), add_zero]
  refine ⟨∑ w ∈ hSf.toFinset, (f₀ w + g w), ⟨?_, ?_, ?_, ?_, ?_⟩, compS⟩
  · rw [Finset.smul_sum]
    exact Finset.sum_induction _ (· ∈ hat L₀) (fun _ _ => add_mem_hat) zero_mem_hat
      (fun w hw => by
        rw [smul_add]
        exact add_mem_hat (HB w ((hmem w).mp hw)).2.1 (hg w ((hmem w).mp hw)).2.1)
  · intro x hx y hy
    rw [mem_OA_iff_idem]
    intro v
    rw [idem_mul_hA]
    by_cases h1 : π ∈ (cP v).asIdeal
    · obtain ⟨-, -, -, hiff⟩ := HB (cP v) h1
      have hx' : InCmp (cjA D (idem (cP v))) L₀ (cjA D (idem (cP v)) • x) := by
        rw [cjA_idem]; exact inCmp_idem _ hx
      have key := ((hiff _).mp hx').2.1 (idem (cP v) • y) (inCmp_idem _ hy)
      have e1 : hA X x (idem (cP v) • y) =
          cjA D (hA X (idem (cP v) • y) (cjA D (idem (cP v)) • x)) := by
        rw [cjA_hA, hA_smul_left, hA_smul_right, ← mul_assoc, ← map_mul, idem_mul_self]
      rw [e1]; exact cjA_mem key
    · by_cases h2 : π ∈ v.asIdeal
      · obtain ⟨-, -, -, hiff⟩ := HB v h2
        have hy' : InCmp (cjA D (idem v)) L₀ (cjA D (idem v) • y) := by
          rw [cjA_idem]; exact inCmp_idem _ hy
        have key := ((hiff _).mp hy').2.1 (idem v • x) (inCmp_idem _ hx)
        rw [← cjA_idem]
        have e1 : hA X x (cjA D (idem v) • y) = hA X (idem v • x) (cjA D (idem v) • y) := by
          rw [hA_smul_left, hA_smul_right, cjA_cjA, ← mul_assoc, idem_mul_self]
        rw [e1]; exact key
      · have hT : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) ∉ (cP v).asIdeal := by
          rw [T_mem_iff hπ, cP_cP]; tauto
        have hloc := (H.2.1 (cP v) (idem (cP v)) (isPlIdem_idem _) hT (idem (cP v) • y)).mp
          (inCmp_idem _ hy)
        exact (mem_hat_dualL_iff H.1 _).mp hloc.1 x hx
  · intro y hy
    rw [mem_OA_iff_idem]
    intro v
    rw [← hA_smul_left]
    by_cases h1 : π ∈ v.asIdeal
    · rw [compS v h1]
      obtain ⟨hf, -, -, hiff⟩ := HB v h1
      have hy' : InCmp (cjA D (idem v)) L₀ (cjA D (idem v) • y) := by
        rw [cjA_idem]; exact inCmp_idem _ hy
      have key := ((hiff _).mp hy').2.2
      rwa [hA_smul_right, cjA_cjA, ← hA_smul_left, hf] at key
    · by_cases h2 : π ∈ (cP v).asIdeal
      · rw [compC v h2, ← cjA_hA]; exact cjA_mem ((hg (cP v) h2).2.2.1 y hy)
      · rw [comp0 v h1 h2, show hA X 0 y = 0 by simpa using hA_smul_left X 0 0 y]
        exact (OA D).zero_mem
  · rw [mem_OA_iff_idem]
    intro v
    rw [mul_sub, idem_mul_hA]
    by_cases h1 : π ∈ v.asIdeal
    · rw [compC (cP v) (by rwa [cP_cP]), cP_cP]
      rw [← (hg v h1).1, hA_smul_right, cjA_cjA, ← hA_smul_left, compS v h1, (hg v h1).2.2.2.1, sub_self]
      exact (OA D).zero_mem
    · by_cases h2 : π ∈ (cP v).asIdeal
      · rw [compS (cP v) h2]
        obtain ⟨hf, -⟩ := HB (cP v) h2
        rw [← hf, hA_smul_right, ← hA_smul_left, cjA_idem, cP_cP, compC v h2, ← cjA_hA,
          (hg (cP v) h2).2.2.2.1, map_mul, cjA_idem, cP_cP, hσTi, sub_self]
        exact (OA D).zero_mem
      · rw [comp0 (cP v) h2 (by rwa [cP_cP]), hA0', zero_sub]
        apply neg_mem
        exact (idem_mul_inv_mem_iff u v).mpr (by rw [T_mem_iff hπ]; tauto)
  · intro y hy
    have h5 : ∀ w, π ∈ w.asIdeal → ∃ a ∈ OA D, idem w • y - a • f₀ w ∈ hat L₀ :=
      fun w hw => (hg w hw).2.2.2.2.1 y hy
    have h6 : ∀ w, π ∈ w.asIdeal → ∃ a ∈ OA D, cjA D (idem w) • y - a • g w ∈ hat L₀ :=
      fun w hw => (hg w hw).2.2.2.2.2 y hy
    choose! a1 ha1 hy1 using h5
    choose! a2 ha2 hy2 using h6
    have hca := fun v => idem_smul_sum_eq_ite hSf.toFinset (fun w => idem w * a1 w) (fun w => idem (cP w) * a2 w)
      (fun w _ => by rw [smul_eq_mul, ← mul_assoc, idem_mul_self])
      (fun w _ => by rw [smul_eq_mul, ← mul_assoc, idem_mul_self]) v
    simp only [smul_eq_mul] at hca
    refine ⟨∑ w ∈ hSf.toFinset, (idem w * a1 w + idem (cP w) * a2 w), ?_, ?_⟩
    · exact Subring.sum_mem _ (fun w hw => add_mem (mul_mem (idem_mem w) (ha1 w ((hmem w).mp hw)))
        (mul_mem (idem_mem _) (ha2 w ((hmem w).mp hw))))
    · refine mem_hat_of_idem H.1.fg (fun v => ?_)
      rw [smul_sub, smul_comm (idem v)]
      by_cases h1 : π ∈ v.asIdeal
      · rw [compS v h1]
        obtain ⟨hf, -⟩ := HB v h1
        have e1 : (∑ w ∈ hSf.toFinset, (idem w * a1 w + idem (cP w) * a2 w)) • f₀ v = a1 v • f₀ v := by
          rw [← hf, smul_smul, smul_smul, mul_comm _ (idem v), hca, if_pos ((hmem v).mpr h1),
            if_neg (fun h => pi_notMem_cP hπ h1 ((hmem _).mp h)), add_zero, mul_comm (idem v)]
        rw [e1]; exact hy1 v h1
      · by_cases h2 : π ∈ (cP v).asIdeal
        · rw [compC v h2]
          have e1 : (∑ w ∈ hSf.toFinset, (idem w * a1 w + idem (cP w) * a2 w)) • g (cP v) =
              a2 (cP v) • g (cP v) := by
            rw [← hgw (cP v) h2, smul_smul, smul_smul, mul_comm _ (idem (cP (cP v))), cP_cP, hca,
              if_neg (fun h => hnot v h2 ((hmem v).mp h)), if_pos ((hmem _).mpr h2), zero_add,
              cP_cP, mul_comm (idem v)]
          have key := hy2 (cP v) h2
          rw [cjA_idem, cP_cP] at key
          rw [e1]; exact key
        · rw [comp0 v h1 h2, smul_zero, sub_zero]
          have hT : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) ∉ v.asIdeal := by
            rw [T_mem_iff hπ]; tauto
          have hyd : y ∈ hat (Formalism.L2.Herm.dualL D.sp.cm X L₀) := (mem_hat_dualL_iff H.1 y).mpr hy
          exact ((H.2.1 v (idem v) (isPlIdem_idem v) hT (idem v • y)).mpr (inCmp_idem _ hyd)).1
end GlobalTheory.AdIsom.BaseVec
