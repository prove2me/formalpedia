-- Prove2me | solution 1 for GlobalTheory.Mem.SymFrameRed.main_kv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:19.442334+00:00
-- url     : https://prove2.me/submissions/f872af0f-bad7-4bd5-84f7-3ed50124f288

import Mathlib
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemUnipSymBc
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_5b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFrameReducesToBasisModPlace
import Theorems.hex_c4.hex_0b.Thm_GlobalTheory_Mem_SymFrameRed_gram_flagV
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_Mem_SymFrameRed_flagV_mem
import Theorems.hex_3d.hex_ee.Thm_GlobalTheory_Mem_SymFrameRed_r_eq
import Theorems.hex_d0.hex_0e.Thm_GlobalTheory_Mem_SymFrameRed_hhat_neg
import Theorems.hex_04.hex_4d.Thm_GlobalTheory_Mem_SymFrameRed_sg_ite
import Theorems.hex_4a.hex_d8.Thm_GlobalTheory_Mem_SymFrameRed_wLf_eq
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Mem_SymFrameRed_zmod_Wq
import Theorems.hex_46.hex_0b.Thm_GlobalTheory_Mem_SymFrameRed_sw
import Theorems.hex_71.hex_c8.Thm_GlobalTheory_Mem_SymFrameRed_sw0
import Theorems.hex_3e.hex_77.Thm_GlobalTheory_Mem_SymFrameRed_ew_at
import Theorems.hex_27.hex_8f.Thm_GlobalTheory_Mem_SymFrameRed_ew_not
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e9.hex_59.Thm_Formalism_L2_SG_Pf_KppFrameW_exists_lifts
import Theorems.hex_c6.hex_d7.Thm_Formalism_L2_SG_Pf_KppFrameW_gram_lift
import Theorems.hex_33.hex_af.Thm_Formalism_L2_SG_Pf_KppFrameW_isRedBasis_of_gram
import Theorems.hex_b6.hex_60.Thm_Formalism_L2_SG_Pf_KppFrameW_rep_comp
import Theorems.hex_31.hex_6e.Thm_Formalism_L2_SG_Pf_KppFrameW_rep_exists
import Theorems.hex_b9.hex_d1.Thm_Formalism_L2_SG_Pf_KppFrameW_rep_self
import Theorems.hex_0b.hex_ab.Thm_Formalism_L2_SG_Pf_KppFrameW_rep_unique
import Theorems.hex_ec.hex_04.Thm_Formalism_L2_SG_Pf_RowDictPf_card_res_host
import Theorems.hex_ef.hex_91.Thm_Formalism_L2_SG_Pf_RowDictPf_card_wB
import Theorems.hex_5c.hex_66.Thm_Formalism_L2_SG_Pf_RowDictPf_wLat_eq
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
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
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
import Theorems.hex_b1.hex_de.Thm_PIW_AdelClassFin_DictGen_iv_mem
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymFrameRed
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.KppFrameW
variable {D : D7}
namespace GlobalTheory.Mem.SymFrameRed
theorem _root_.solution (X : HidaSetting D) (b : Fin D.R.r → Fin X.B.I.n → X.B.I.E) (kv : Σ k : Fin 2, D.nd.PlG k)
    (hb : IsRedBasis X (D.naut.plGw kv.1 kv.2) b) (π : Equiv.Perm (Fin D.R.r)) :
    ∃ P : GL (Fin D.R.r) (ZMod (D.host.g kv.1)), ∀ j,
      GlobalTheory.Mem.SymFrame.symVec X (D.naut.plGw kv.1 kv.2) (π.symm j) -
        ∑ i, ((((P : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) i j).val : ℕ) :
          X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • incl X.B.I (b i) ∈ wLf X (D.naut.plGw kv.1 kv.2) := by
  have hp := D.host.g_prime kv.1
  have hcard : Nat.card (𝓞 X.B.I.E ⧸ (wB X (D.naut.plGw kv.1 kv.2)).asIdeal) = D.host.g kv.1 := by
    rw [card_wB, card_res_host]
  haveI : NeZero (D.host.g kv.1) := ⟨hp.ne_zero⟩
  have hm : D.R.r = X.B.I.n := X.n_eq.symm
  have hb0 : IsRedBasis0 X.B.I (wB X (D.naut.plGw kv.1 kv.2)) b := by
    have h := hb
    unfold IsRedBasis at h
    rw [wLat_eq] at h
    exact h

  have fam : ∀ x, ((∃ i, x = X.bw i) ∨ (∃ i, x = X.bwd i)) → ZMod' X.B.I X.B.g (hA X.B.I X.z0 x) ∧
      ∀ a, ZMod' X.B.I X.B.g (hA X.B.I (X.e0 a) x) ∧ ZMod' X.B.I X.B.g (hA X.B.I (X.f0 a) x) := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(X.weightVectorsIntegral i).1, fun a => ⟨((X.weightVectorsIntegral i).2.2 a).1, ((X.weightVectorsIntegral i).2.2 a).2.1⟩⟩
    · exact ⟨(X.weightVectorsIntegral i).2.1, fun a => ⟨((X.weightVectorsIntegral i).2.2 a).2.2.1, ((X.weightVectorsIntegral i).2.2 a).2.2.2⟩⟩
  have hε : ∀ j, (∃ i, GlobalTheory.Mem.SymFrame.epsW X (D.naut.plGw kv.1 kv.2) j = X.bw i) ∨
      (∃ i, GlobalTheory.Mem.SymFrame.epsW X (D.naut.plGw kv.1 kv.2) j = X.bwd i) := by
    intro j
    unfold GlobalTheory.Mem.SymFrame.epsW
    split_ifs
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hεd : ∀ j, (∃ i, epsD X (D.naut.plGw kv.1 kv.2) j = X.bw i) ∨
      (∃ i, epsD X (D.naut.plGw kv.1 kv.2) j = X.bwd i) := by
    intro j
    unfold epsD
    split_ifs
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
  have hbb : ∀ i j, hhat X.B.I (epsD X (D.naut.plGw kv.1 kv.2) i) (GlobalTheory.Mem.SymFrame.epsW X (D.naut.plGw kv.1 kv.2) j) -
      (if i = j then 1 else 0) ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := by
    intro i j
    by_cases hE : GlobalTheory.Mem.SymFrame.EwAt X (D.naut.plGw kv.1 kv.2)
    · simp only [epsD, GlobalTheory.Mem.SymFrame.epsW, if_pos hE]
      have h1 := zmod_Wq X kv (X.bw_dual i j)
      have h2 : (if i = j then X.ew - 1 else 0) ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := by
        split_ifs
        · rw [← neg_sub]; exact neg_mem (ew_at X kv hE)
        · exact zero_mem _
      have e : hhat X.B.I (X.bwd i) (X.bw j) - (if i = j then 1 else 0) =
          (hA X.B.I (X.bwd i) (X.bw j) - if i = j then X.ew else 0) + (if i = j then X.ew - 1 else 0) := by
        show _ = (hhat X.B.I (X.bwd i) (X.bw j) - if i = j then X.ew else 0) + (if i = j then X.ew - 1 else 0)
        split_ifs <;> ring
      rw [e]
      exact add_mem h1 h2
    · simp only [epsD, GlobalTheory.Mem.SymFrame.epsW, if_neg hE]
      have h1 := sw X kv (X.bw_dual (Fin.rev j) (Fin.rev i))
      have h2 : (if i = j then sg X.B.I X.ew - 1 else 0) ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := by
        split_ifs
        · rw [← neg_sub]; exact neg_mem (ew_not X kv hE)
        · exact zero_mem _
      have e : hhat X.B.I (X.bw (Fin.rev i)) (X.bwd (Fin.rev j)) - (if i = j then 1 else 0) =
          (hhat X.B.I (X.bw (Fin.rev i)) (X.bwd (Fin.rev j)) -
            sg X.B.I (if Fin.rev j = Fin.rev i then X.ew else 0)) + (if i = j then sg X.B.I X.ew - 1 else 0) := by
        by_cases h : i = j
        · subst h; simp only [if_true]; ring
        · have h' : ¬ Fin.rev j = Fin.rev i := fun h' => h (Fin.rev_injective h').symm
          simp only [h, h', if_false, map_zero, sub_zero, add_zero]
      rw [e]
      exact add_mem h1 h2

  let fr : Fin D.R.r → VA X.B.I := fun j => GlobalTheory.Mem.SymFrame.symVec X (D.naut.plGw kv.1 kv.2) (π.symm j)
  let frd : Fin D.R.r → VA X.B.I := fun i =>
    GlobalTheory.SeeConjRead.flagV D.R.rS D.R.k D.R.r X.f0 X.e0 (epsD X (D.naut.plGw kv.1 kv.2)) (-X.z0) (π.symm i)
  have hbwL : ∀ x, ((∃ i, x = X.bw i) ∨ (∃ i, x = X.bwd i)) → x ∈ X.B.I.Lf := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (X.vectorsInLattice.2.2 i).1
    · exact (X.vectorsInLattice.2.2 i).2
  have hfr : ∀ j, fr j ∈ X.B.I.Lf := fun j =>
    flagV_mem (· ∈ X.B.I.Lf) (zero_mem _) (fun a => (X.vectorsInLattice.1 a).1) (fun a => (X.vectorsInLattice.1 a).2)
      (fun i => hbwL _ (hε i)) X.vectorsInLattice.2.1 _
  have hfrd : ∀ i, frd i ∈ X.B.I.Lf := fun j =>
    flagV_mem (· ∈ X.B.I.Lf) (zero_mem _) (fun a => (X.vectorsInLattice.1 a).2) (fun a => (X.vectorsInLattice.1 a).1)
      (fun i => hbwL _ (hεd i)) (neg_mem X.vectorsInLattice.2.1) _
  have hG : GramW (wB X (D.naut.plGw kv.1 kv.2)) fr frd := by
    intro i j
    have := gram_flagV (Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2))).toAddSubgroup (hhat X.B.I) (r_eq D)
      X.e0 X.f0 X.f0 X.e0 (GlobalTheory.Mem.SymFrame.epsW X (D.naut.plGw kv.1 kv.2)) (epsD X (D.naut.plGw kv.1 kv.2))
      X.z0 (-X.z0)
      (fun a c => by
        have h := sw X kv (X.gramIntegral c a).2.2
        rw [sg_ite, map_one] at h
        simpa only [@eq_comm _ c a, Submodule.mem_toAddSubgroup] using h)
      (fun a j => zmod_Wq X kv ((fam _ (hε j)).2 a).2)
      (fun a => zmod_Wq X kv ((X.formsAtZero.2 a).2))
      (fun a c => zmod_Wq X kv (X.gramIntegral a c).2.1)
      (fun i c => sw0 X kv ((fam _ (hεd i)).2 c).1)
      hbb
      (fun i => sw0 X kv (fam _ (hεd i)).1)
      (fun i c => sw0 X kv ((fam _ (hεd i)).2 c).2)
      (fun c => by
        show hhat X.B.I (-X.z0) (X.e0 c) ∈ _
        rw [hhat_neg]; exact neg_mem (sw0 X kv (X.formsAtZero.2 c).1))
      (fun j => by
        show hhat X.B.I (-X.z0) _ ∈ _
        rw [hhat_neg]; exact neg_mem (zmod_Wq X kv (fam _ (hε j)).1))
      (by
        show hhat X.B.I (-X.z0) X.z0 - 1 ∈ _
        rw [hhat_neg, show -hhat X.B.I X.z0 X.z0 - 1 = -(hhat X.B.I X.z0 X.z0 + 1) by ring]
        exact neg_mem (zmod_Wq X kv X.formsAtZero.1))
      (fun c => by
        show hhat X.B.I (-X.z0) (X.f0 c) ∈ _
        rw [hhat_neg]; exact neg_mem (sw0 X kv (X.formsAtZero.2 c).2))
      (fun a c => zmod_Wq X kv (X.gramIntegral a c).1)
      (fun a j => zmod_Wq X kv ((fam _ (hε j)).2 a).1)
      (fun a => zmod_Wq X kv ((X.formsAtZero.2 a).1))
      (fun a c => zmod_Wq X kv (X.gramIntegral a c).2.2)
      (π.symm i) (π.symm j)
    simp only [Equiv.apply_eq_iff_eq, Submodule.mem_toAddSubgroup] at this
    exact this
  obtain ⟨c, hc⟩ := exists_lifts hp hcard hfr
  have hcL : ∀ j, c j ∈ X.B.I.L := fun j => (hc j).1
  have hcq : ∀ j, fr j - iv X.B.I (c j) ∈ Lq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := fun j => (hc j).2
  have hG' := gram_lift hfrd hG hcq
  have hcB : IsRedBasis0 X.B.I (wB X (D.naut.plGw kv.1 kv.2)) c := isRedBasis_of_gram hp hcard hm hfrd hcL hG'
  choose Pc hPc using fun j => rep_exists hp hcard hb0 (hfr j)
  choose Qc hQc using fun j => rep_exists hp hcard hcB (DictLat.iv_mem X.B.I (hb0.1 j))
  let P : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)) := Matrix.of fun k j => Pc j k
  let Q : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)) := Matrix.of fun k j => Qc j k
  have hP : ∀ j, RepV (wB X (D.naut.plGw kv.1 kv.2)) (D.host.g kv.1) (fun k => iv X.B.I (b k)) (iv X.B.I (c j))
      (fun k => P k j) := by
    intro j
    have h1 := hPc j
    unfold RepV at h1 ⊢
    have := sub_mem h1 (hcq j)
    convert this using 1
    simp only [P, Matrix.of_apply]
    abel
  have hQ : ∀ j, RepV (wB X (D.naut.plGw kv.1 kv.2)) (D.host.g kv.1) (fun k => iv X.B.I (c k)) (iv X.B.I (b j))
      (fun k => Q k j) := hQc
  have hPQ : P * Q = 1 := by
    ext i j
    have h1 := rep_comp hp hcard hb0.1 (hQ j) hP
    have h2 := rep_self (w := wB X (D.naut.plGw kv.1 kv.2)) hp (fun k => iv X.B.I (b k)) j
    have := rep_unique hp hcard hm hb0 h1 h2
    have := congrFun this i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have hQP : Q * P = 1 := (Matrix.mul_eq_one_comm_of_card_eq (Fin D.R.r) (Fin D.R.r) _ rfl).mp hPQ
  refine ⟨⟨P, Q, hPQ, hQP⟩, fun j => ?_⟩
  rw [wLf_eq]
  exact hPc j
end GlobalTheory.Mem.SymFrameRed
