-- Prove2me | solution 1 for GlobalTheory.HeckeLocMatrix.exists_local_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:27:41.317377+00:00
-- url     : https://prove2.me/submissions/6492c8f0-979f-43e6-9f69-dbd1804767b6

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_7e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneSubIdempotentSmulMemCompletionPrimeMul
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalHeckeMatrixIntermediateLattice
import Theorems.hex_3f.hex_5c.Thm_GlobalTheory_HeckeLocMatrix_relIndex_eq_index_of_reading
import Theorems.hex_5d.hex_95.Thm_GlobalTheory_HeckeLocMatrix_mulVec_mem
import Theorems.hex_b6.hex_6a.Thm_GlobalTheory_HeckeLocMatrix_mem_range_iff
import Theorems.hex_f9.hex_cf.Thm_GlobalTheory_HeckeLocMatrix_exists_index_pow
import Theorems.hex_0f.hex_58.Thm_GlobalTheory_HeckeLocMatrix_smul_mem_hat
import Theorems.hex_8e.hex_52.Thm_GlobalTheory_HeckeLocMatrix_mem_iff_ePart
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_4b.hex_98.Thm_GlobalTheory_AdLat_Scale_smul_mem_hat
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_AdLat_hat_rational_points_and_approx
import Theorems.hex_b6.hex_d4.Thm_GlobalTheory_AdelicUnimod_mulVec_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_d6.hex_9c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_right
import Theorems.hex_23.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_succ
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_84.hex_db.Thm_GlobalTheory_SplitPlace_idem_mem
import Theorems.hex_81.hex_06.Thm_GlobalTheory_SplitPlace_isUnif
import Theorems.hex_0c.hex_9e.Thm_GlobalTheory_SplitPlace_unif_facts
import Theorems.hex_d7.hex_89.Thm_GlobalTheory_SplitUnif_card_residueField
import Theorems.hex_a5.hex_bd.Thm_GlobalTheory_SplitUnif_lt_one_iff
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_right
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_succ
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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



set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
open IsDedekindDomain Formalism.L2.NTheta
open scoped Matrix
open GlobalTheory GlobalTheory.HeckeLocMatrix
open Formalism.L2.Theta
open scoped TensorProduct
set_option maxHeartbeats 10000000
namespace GlobalTheory.HeckeLocMatrix
theorem _root_.solution : ∀ (D : D7) (P : Formalism.L2.DIV.Pl D.host.E) (e : AE D) (ϖ : 𝓞 D.host.E) (k n : ℕ)
    (v : HeightOneSpectrum (𝓞 D.host.F)) (π : GlobalTheory.SplitPlace.RF D →+* Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv D.host.F v)
    (s : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv D.host.F v → AE D)
    (Λ M : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (t : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv D.host.F v)
    (T C : GL (Fin n) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv D.host.F v)),
    IsIdemAt e P → ϖ ∈ P.asIdeal → ϖ ∉ P.asIdeal ^ 2 →
    (∀ x, s (π (finPart D x)) = e * x) → (∀ a, π (finPart D (s a)) = a) →
    (∀ x, finPart D (s (π x)) = finPart D e * x) →
    (∀ x, finPart D e * x ∈ intAE D ↔ π x ∈ Formalism.UG.Ov D.host.F v) →
    (∀ x : D.host.F, π (finPart D (incA D (algebraMap D.host.F D.host.E x))) =
      algebraMap D.host.F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv D.host.F v) x) →
    Λ.FG → Submodule.span D.host.E (Λ : Set (Fin n → D.host.E)) = ⊤ →
    P.asIdeal • Λ ≤ M → M ≤ Λ → M.toAddSubgroup.relIndex Λ.toAddSubgroup = Ideal.absNorm P.asIdeal ^ k →
    t ≠ 0 →
    (∀ y : Fin n → GlobalTheory.SplitPlace.RF D, finPart D e • y ∈ GlobalTheory.AdLat.hat D.host.F (Λ : Set (Fin n → D.host.E)) ↔
      ∀ i, ((t • T.1) *ᵥ fun j => π (y j)) i ∈ Formalism.UG.Ov D.host.F v) →
    (∀ y : Fin n → GlobalTheory.SplitPlace.RF D, finPart D e • y ∈ GlobalTheory.AdLat.hat D.host.F (M : Set (Fin n → D.host.E)) ↔
      ∀ i, ((C⁻¹ : GL (Fin n) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv D.host.F v)).1 *ᵥ fun j => π (y j)) i ∈ Formalism.UG.Ov D.host.F v) →
    ∃ Z : GL (Fin n) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv D.host.F v), (∀ i j, Z.1 i j ∈ Formalism.UG.Ov D.host.F v) ∧
      (∀ i j, π (finPart D (incA D (ϖ : D.host.E))) * (Z⁻¹).1 i j ∈ Formalism.UG.Ov D.host.F v) ∧
      Valued.v Z.1.det = Valued.v (π (finPart D (incA D (ϖ : D.host.E)))) ^ k ∧
      ∀ y : Fin n → GlobalTheory.SplitPlace.RF D, (finPart D e • y ∈ GlobalTheory.AdLat.hat D.host.F (M : Set (Fin n → D.host.E)) ↔
        ∀ i, (((Z⁻¹).1 * (t • T.1)) *ᵥ fun j => π (y j)) i ∈ Formalism.UG.Ov D.host.F v) := by
  intro D P e ϖ k n v π s Λ M t T C he h1 h2 hs1 hs2 hs3 h4 h5 hΛfg hΛsp hPM hMΛ hidx ht hΛ hM
  set w := π (finPart D (incA D (ϖ : D.host.E))) with hw
  have hu := GlobalTheory.SplitPlace.isUnif he h4 h5 ϖ h1 h2
  obtain ⟨hw0, hwO⟩ := GlobalTheory.SplitPlace.unif_facts hu
  have hπe : π (finPart D e) = 1 := by
    have := congrArg π (hs3 1)
    rwa [hs2, mul_one, map_one, eq_comm] at this
  have hmono : GlobalTheory.AdLat.hat D.host.F (M : Set (Fin n → D.host.E)) ≤ GlobalTheory.AdLat.hat D.host.F (Λ : Set (Fin n → D.host.E)) := by
    refine AddSubgroup.closure_mono ?_
    rintro _ ⟨a, ha, x, hx, rfl⟩
    exact ⟨a, ha, x, hMΛ hx, rfl⟩
  let Z : GL (Fin n) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv D.host.F v) :=
    ⟨t • T.1 * C.1, t⁻¹ • (C⁻¹).1 * (T⁻¹).1, by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [inv_mul_cancel₀ ht, one_smul, mul_assoc, ← mul_assoc C.1, Units.mul_inv, one_mul, Units.mul_inv], by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_inv_cancel₀ ht, one_smul, mul_assoc, ← mul_assoc (T⁻¹).1, Units.inv_mul, one_mul, Units.inv_mul]⟩
  have hZ : Z.1 = t • T.1 * C.1 := rfl
  have hZi : (Z⁻¹).1 = t⁻¹ • (C⁻¹).1 * (T⁻¹).1 := rfl
  have hZC : (Z⁻¹).1 * (t • T.1) = (C⁻¹).1 := by
    rw [hZi]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_inv_cancel₀ ht, one_smul, mul_assoc, Units.inv_mul, mul_one]
  have hsec : ∀ u : Fin n → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv D.host.F v, (fun j => π ((fun i => finPart D (s (u i))) j)) = u := by
    intro u; funext j; exact hs2 _
  have hZint : ∀ i j, Z.1 i j ∈ Formalism.UG.Ov D.host.F v := by
    intro i j
    have hy := (hM (fun i => finPart D (s ((C.1 *ᵥ Pi.single j 1) i)))).2 (by
      intro l
      rw [hsec, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      rcases eq_or_ne l j with rfl | hl
      · simp only [Pi.single_eq_same]; exact one_mem _
      · rw [Pi.single_eq_of_ne hl]; exact zero_mem _)
    have := (hΛ _).1 (hmono hy) i
    rwa [hsec, Matrix.mulVec_mulVec, ← hZ, Matrix.mulVec_single_one] at this

  have hwZ : ∀ i j, w * (Z⁻¹).1 i j ∈ Formalism.UG.Ov D.host.F v := by
    intro i j
    obtain ⟨u, hu⟩ : ∃ u, u = (t⁻¹ • (T⁻¹).1) *ᵥ (Pi.single j 1 : Fin n → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv D.host.F v) := ⟨_, rfl⟩
    have hTu : (t • T.1) *ᵥ u = Pi.single j 1 := by
      rw [hu, Matrix.mulVec_mulVec]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht, mul_inv_cancel₀ ht, one_smul,
        Units.mul_inv, Matrix.one_mulVec]
    have hy := (hΛ (fun i => finPart D (s (u i)))).2 (by
      intro l
      rw [hsec, hTu]
      rcases eq_or_ne l j with rfl | hl
      · simp only [Pi.single_eq_same]; exact one_mem _
      · rw [Pi.single_eq_of_ne hl]; exact zero_mem _)
    have hz := GlobalTheory.AdLat.Scale.smul_mem_hat (F := D.host.F) (L := (Λ : Set (Fin n → D.host.E)))
      (L' := (M : Set (Fin n → D.host.E))) (a := (ϖ : D.host.E)) (fun x hx => by
        have := hPM (Submodule.smul_mem_smul h1 hx)
        have e : (ϖ : D.host.E) • x = ϖ • x := algebraMap_smul D.host.E ϖ x
        rw [SetLike.mem_coe, e]
        exact this) hy
    have hz' : finPart D e • (fun i => finPart D (incA D (ϖ : D.host.E)) * finPart D (s (u i))) ∈
        GlobalTheory.AdLat.hat D.host.F (M : Set (Fin n → D.host.E)) := by
      convert hz using 1
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm]
      rfl
    have e2 : (fun l => π (finPart D (incA D (ϖ : D.host.E)) * finPart D (s (u l)))) = w • u := by
      funext l
      exact (map_mul π _ _).trans (congrArg (fun z => π (finPart D (incA D (ϖ : D.host.E))) * z) (hs2 (u l)))
    have h6 := (hM _).1 hz' i
    beta_reduce at h6
    rw [e2, Matrix.mulVec_smul, hu, Matrix.mulVec_mulVec] at h6
    have e4 : (C⁻¹).1 * (t⁻¹ • (T⁻¹).1) = t⁻¹ • (C⁻¹).1 * (T⁻¹).1 := by
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    have e3 : (Z⁻¹).1 i j = (((C⁻¹).1 * (t⁻¹ • (T⁻¹).1)) *ᵥ (Pi.single j (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv D.host.F v))) i := by
      rw [e4, ← hZi, Matrix.mulVec_single_one]
      rfl
    rw [Pi.smul_apply, smul_eq_mul, ← e3] at h6
    exact h6
  refine ⟨Z, hZint, hwZ, ?_, fun y => by rw [hZC]; exact hM y⟩

  have hint : finPart D e ∈ intAE D := GlobalTheory.SplitPlace.idem_mem he.1.1
  have happ := GlobalTheory.AdLat.hat_rational_points_and_approx D.host.F D.host.E n Λ hΛfg hΛsp
  obtain ⟨m, hm, hidx'⟩ := exists_index_pow Z hZint hu
  suffices hkm : m = k by rw [hm, hkm]
  let φ : D.host.E →+* v.adicCompletion D.host.F := (π.comp (finPart D)).comp (incA D)
  have hP : ∀ x : 𝓞 D.host.E, x ∈ P.asIdeal ↔ Valued.v (φ x) < 1 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx0 : Valued.v (φ x) ≠ 0 := by
        rw [Valuation.ne_zero_iff, map_ne_zero]
        exact fun h => hx (Subtype.ext h)
      rw [he.2 x hx, map_mul, h4]
      show ¬ Valued.v (φ (x : D.host.E)⁻¹) ≤ 1 ↔ _
      rw [map_inv₀, map_inv₀, not_le, one_lt_inv₀ (zero_lt_iff.2 hx0)]
  have hq : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers D.host.F)) = Ideal.absNorm P.asIdeal :=
    GlobalTheory.SplitUnif.card_residueField v φ P h5 hP
  have hfvΛ : ∀ x ∈ Λ, ∀ i, ((t • T.1) *ᵥ fun j => π ((GlobalTheory.AdLat.fv D.host.F x : Fin n → GlobalTheory.SplitPlace.RF D) j)) i ∈
      Formalism.UG.Ov D.host.F v :=
    fun x hx => (hΛ _).1 (smul_mem_hat D Λ hint ((happ.1 x).2 hx))
  have hfv0 : (fun j => π ((GlobalTheory.AdLat.fv D.host.F (0 : Fin n → D.host.E) : Fin n → GlobalTheory.SplitPlace.RF D) j)) = 0 := by
    funext j
    simp only [GlobalTheory.AdLat.fv, Pi.zero_apply, TensorProduct.tmul_zero, map_zero]
  have hfvadd : ∀ x y : Fin n → D.host.E,
      (fun j => π ((GlobalTheory.AdLat.fv D.host.F (x + y) : Fin n → GlobalTheory.SplitPlace.RF D) j)) =
        (fun j => π ((GlobalTheory.AdLat.fv D.host.F x : Fin n → GlobalTheory.SplitPlace.RF D) j)) +
          (fun j => π ((GlobalTheory.AdLat.fv D.host.F y : Fin n → GlobalTheory.SplitPlace.RF D) j)) := by
    intro x y
    funext j
    simp only [GlobalTheory.AdLat.fv, Pi.add_apply, TensorProduct.tmul_add, map_add]
  let Ψ : Λ.toAddSubgroup →+ (Fin n → Formalism.UG.Ov D.host.F v) :=
    { toFun := fun x i => ⟨_, hfvΛ x.1 x.2 i⟩
      map_zero' := by
        funext i
        apply Subtype.ext
        show ((t • T.1) *ᵥ fun j => π ((GlobalTheory.AdLat.fv D.host.F (0 : Fin n → D.host.E) : Fin n → GlobalTheory.SplitPlace.RF D) j)) i = 0
        rw [hfv0, Matrix.mulVec_zero]
        rfl
      map_add' := by
        intro x y
        funext i
        apply Subtype.ext
        show ((t • T.1) *ᵥ fun j => π ((GlobalTheory.AdLat.fv D.host.F (x.1 + y.1) : Fin n → GlobalTheory.SplitPlace.RF D) j)) i = _
        rw [hfvadd, Matrix.mulVec_add]
        rfl }
  have hΨ : ∀ x : Λ.toAddSubgroup, (fun j => ((Ψ x j : Formalism.UG.Ov D.host.F v) : v.adicCompletion D.host.F)) =
      (t • T.1) *ᵥ fun j => π ((GlobalTheory.AdLat.fv D.host.F x.1 : Fin n → GlobalTheory.SplitPlace.RF D) j) := fun x => rfl
  have hmem : ∀ x : Λ.toAddSubgroup, (x : Fin n → D.host.E) ∈ M.toAddSubgroup ↔
      Ψ x ∈ (LinearMap.range (Matrix.toLin' (intMat Z hZint))).toAddSubgroup := by
    intro x
    rw [Submodule.mem_toAddSubgroup, mem_iff_ePart D P e Λ M he hΛfg hΛsp hPM hMΛ x.1 x.2, hM,
      Submodule.mem_toAddSubgroup, mem_range_iff, hΨ, Matrix.mulVec_mulVec, hZC]

  have hN0 : 0 < Ideal.absNorm P.asIdeal :=
    Nat.pos_of_ne_zero fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hNw : ∃ c ∈ Formalism.UG.Ov D.host.F v, ((Ideal.absNorm P.asIdeal : ℕ) : v.adicCompletion D.host.F) = w * c := by
    have h6 := (hP _).1 (Ideal.absNorm_mem P.asIdeal)
    have h7 : φ ((((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 D.host.E)) : D.host.E) = ((Ideal.absNorm P.asIdeal : ℕ) : v.adicCompletion D.host.F) := by
      show φ (algebraMap (𝓞 D.host.E) D.host.E ((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 D.host.E)) = _
      rw [map_natCast, map_natCast]
    rw [h7, GlobalTheory.SplitUnif.lt_one_iff] at h6
    refine ⟨((Ideal.absNorm P.asIdeal : ℕ) : v.adicCompletion D.host.F) / w, ?_, by rw [mul_div_cancel₀ _ hw0]⟩
    show Valued.v (((Ideal.absNorm P.asIdeal : ℕ) : v.adicCompletion D.host.F) / w) ≤ 1
    rw [map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le
    rw [hu]
    exact h6
  obtain ⟨c, hc, hcN⟩ := hNw
  have hsurj : ∀ b : Fin n → Formalism.UG.Ov D.host.F v, ∃ x : Λ.toAddSubgroup,
      b - Ψ x ∈ (LinearMap.range (Matrix.toLin' (intMat Z hZint))).toAddSubgroup := by
    intro b
    obtain ⟨u, hud⟩ : ∃ u, u = (t⁻¹ • (T⁻¹).1) *ᵥ (fun j => (b j : v.adicCompletion D.host.F)) := ⟨_, rfl⟩
    have hTu : (t • T.1) *ᵥ u = fun j => (b j : v.adicCompletion D.host.F) := by
      rw [hud, Matrix.mulVec_mulVec]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht, mul_inv_cancel₀ ht, one_smul,
        Units.mul_inv, Matrix.one_mulVec]
    have hy := (hΛ (fun i => finPart D (s (u i)))).2 (by
      intro l
      rw [hsec, hTu]
      exact (b l).2)
    obtain ⟨x, hx, z, hz, hdec⟩ := happ.2.1 _ hN0 _ hy
    have hg := (hΛ z).1 (smul_mem_hat D Λ hint hz)
    have hu2 : u = (fun j => π ((GlobalTheory.AdLat.fv D.host.F x : Fin n → GlobalTheory.SplitPlace.RF D) j)) +
        ((Ideal.absNorm P.asIdeal : ℕ) : v.adicCompletion D.host.F) • (fun j => π (z j)) := by
      funext j
      have h8 := congrArg (fun q : Fin n → GlobalTheory.SplitPlace.RF D => π (q j)) hdec
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul, map_add, map_nsmul, hπe, one_mul, hs2] at h8
      rw [h8, nsmul_eq_mul]
      rfl
    refine ⟨⟨x, hx⟩, ?_⟩
    rw [Submodule.mem_toAddSubgroup, mem_range_iff]
    intro i
    have e5 : (fun j => ((b - Ψ ⟨x, hx⟩) j : v.adicCompletion D.host.F)) =
        ((Ideal.absNorm P.asIdeal : ℕ) : v.adicCompletion D.host.F) •
          ((t • T.1) *ᵥ fun j => π (z j)) := by
      have e6 : (fun j => ((b - Ψ ⟨x, hx⟩) j : v.adicCompletion D.host.F)) =
          (fun j => (b j : v.adicCompletion D.host.F)) - fun j => ((Ψ ⟨x, hx⟩ j : Formalism.UG.Ov D.host.F v) : v.adicCompletion D.host.F) := by
        funext j; rfl
      rw [e6, hΨ, ← hTu, hu2, Matrix.mulVec_add, Matrix.mulVec_smul, add_sub_cancel_left]
    rw [e5, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hcN, Pi.smul_apply, smul_eq_mul, mul_comm w c, mul_assoc]
    refine mul_mem hc ?_
    have e7 : w * (((Z⁻¹).1 * (t • T.1)) *ᵥ fun j => π (z j)) i =
        ((w • (Z⁻¹).1) *ᵥ ((t • T.1) *ᵥ fun j => π (z j))) i := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [e7]
    exact mulVec_mem (fun a b => hwZ a b) hg i
  have htr := relIndex_eq_index_of_reading Ψ _ hmem hsurj
  rw [htr, hidx', hq] at hidx
  have h2le : 2 ≤ Ideal.absNorm P.asIdeal := by
    have h9 : Ideal.absNorm P.asIdeal ≠ 1 := fun h => P.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
    omega
  exact Nat.pow_right_injective h2le hidx
end GlobalTheory.HeckeLocMatrix
