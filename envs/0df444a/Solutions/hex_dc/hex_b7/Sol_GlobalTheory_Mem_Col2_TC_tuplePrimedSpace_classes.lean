-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.tuplePrimedSpace_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T21:01:24.349808+00:00
-- url     : https://prove2.me/submissions/d53d4c8c-e76c-4a87-8391-6e2b82207921

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_ba.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartFromAdelicDictionary
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterAtQFiniteOrderAndTrivial
import Definitions.hex_80.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFrameCharacterMulMovedPoint
import Definitions.hex_ff.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFramedLevelIffTwoAdelicPoints
import Definitions.hex_c4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelsTopRowSym
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelLocalGroupEqOfAgreeOffPlaces
import Definitions.hex_b4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFamilyCharacterExponent
import Definitions.hex_f2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimesAwayLevelAndTypePrimes
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UfGLRatHom
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepTwistLevelContainsPrincipalCongruence
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TuplePrimedSpaceClassesLevelAndComparison
import Theorems.hex_8d.hex_02.Thm_GlobalTheory_Mem_Col2_XStepOrb_orbit_inj
import Theorems.hex_ad.hex_f2.Thm_GlobalTheory_Mem_Col2_XStepOrb_orbit_surj
import Theorems.hex_c6.hex_06.Thm_GlobalTheory_Mem_Col2_XStepOrb_stab_iff
import Theorems.hex_0d.hex_91.Thm_GlobalTheory_Mem_Col2_XStepOrb_lev_iff
import Theorems.hex_d2.hex_c0.Thm_GlobalTheory_Mem_Col2_TC_memberLevel_read
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_f6.hex_21.Thm_Formalism_L2_Col_ChainCounts_qOf_ne_zero
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_d0.hex_27.Thm_Formalism_L2_Col_GSD_stab_inj
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_c8.hex_6e.Thm_Formalism_L2_Col_rlh_conjP_conjP
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_8e.hex_ae.Thm_Formalism_L2_Th1_F_ThreeTermRelation_step
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_e6.hex_6b.Thm_Formalism_L2_Th1_H_mem_stdLat
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c9.hex_f6.Thm_Formalism_MainNotions_OrbitPlaces_KG_step
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a0.hex_27.Thm_GlobalTheory_BranchFormula_expOf_apply
import Theorems.hex_81.hex_99.Thm_GlobalTheory_BranchFormula_splitLast_X_lastCol
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_BranchFormula_splitLast_X_lastRow
import Theorems.hex_23.hex_37.Thm_GlobalTheory_BranchFormula_splitLast_X_up
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_83.hex_cd.Thm_GlobalTheory_DualWeyl_mem_stdLat
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_8a.hex_44.Thm_GlobalTheory_FramedForms_stab_inj
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_59.hex_82.Thm_GlobalTheory_Mem_Col2_PtExist_exists_isPtOf_cm
import Theorems.hex_83.hex_18.Thm_GlobalTheory_Mem_Col2_RowTie_L_empty
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_Mem_Col2_TC_spaces_in_coordinates
import Theorems.hex_3e.hex_f4.Thm_GlobalTheory_Mem_Col2_TopCh_chi_mul_topChi_moved
import Theorems.hex_9e.hex_20.Thm_GlobalTheory_Mem_Col2_TopCh_exists_clsG_top
import Theorems.hex_2f.hex_d7.Thm_GlobalTheory_Mem_Col2_TopCh_exists_dep_eq_exp
import Theorems.hex_6b.hex_c8.Thm_GlobalTheory_Mem_Col2_TopCh_levFam_chr_exp
import Theorems.hex_6a.hex_da.Thm_GlobalTheory_Mem_Col2_TopCh_localComponent_congr
import Theorems.hex_94.hex_48.Thm_GlobalTheory_Mem_Col2_TopCh_mem_topU_iff
import Theorems.hex_46.hex_82.Thm_GlobalTheory_Mem_Col2_TopCh_sm_of_lqPrinc
import Theorems.hex_17.hex_38.Thm_GlobalTheory_Mem_Col2_TopCh_topChi_finite_order_and_trivial
import Theorems.hex_aa.hex_49.Thm_GlobalTheory_Mem_Col2_TopCh_topU_le
import Theorems.hex_9b.hex_aa.Thm_GlobalTheory_Mem_Col2_TwistPrimes_twist_primes_away
import Theorems.hex_90.hex_26.Thm_GlobalTheory_Mem_Col2_levOk_base
import Theorems.hex_f7.hex_1a.Thm_GlobalTheory_Mem_Col2_levQX_lam
import Theorems.hex_c4.hex_ad.Thm_GlobalTheory_Mem_Col2_levQX_root
import Theorems.hex_4b.hex_ac.Thm_GlobalTheory_Mem_Col2_mem_levQX
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_Mem_Col2_xiDet_one
import Theorems.hex_f5.hex_06.Thm_GlobalTheory_Mem_ColAd_mem_prinCong_of_sm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_Proof_NormalFormAtPrime_qOf_ne_zero
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_f3.hex_64.Thm_GlobalTheory_TilClass_mem_stabilizer_iff
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
import Theorems.hex_57.hex_16.Thm_GlobalTheory_TopStep_redGL_of_prinCong
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_44.hex_d7.Thm_GlobalTheory_ZCount_mem_stdLat
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.BranchFormula.expOf_apply
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastCol
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastRow
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_up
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
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Mem.Col2.xiDet_one
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open GlobalTheory.Mem.Col2.TopCh GlobalTheory.Mem.Col2.XStepOrb GlobalTheory.TopStep GlobalTheory.Mem.ColAd
attribute [local instance] GlobalTheory.Mem.Col2.TC.neZero_rankXp
set_option maxHeartbeats 20000000
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι) (Q : Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))) (KP : ClsPTied (D := I.rec7 l Z) u), (∀ v, v ∈ Q ↔ I.UnderQ a v) → (∀ v ∈ Q, ((((I.rec7 l Z).mem u).A.T : ℕ) : 𝓞 (I.rec7 l Z).host.F) ∉ v.asIdeal ∧ ∀ j, ((I.rec7 l Z).host.g j : 𝓞 (I.rec7 l Z).host.F) ∉ v.asIdeal) → I.ReadsP I.mu0 KP.lev.Lb KP.lev.U KP.lev.chi (fun c => (KP.y c).1) KP.lat (fun c s => (KP.stabI c s).1) → ∃ K : ClassesAtPrimes (I.fm l u a) (badQ (I.rec7 l Z) Q), K.lev.Lb = KP.lev.Lb ∧ (∃ n : ℕ, 0 < n ∧ ∀ κ, K.lev.chi κ ^ n = 1) ∧ I.ReadsP a K.lev.Lb K.lev.U K.lev.chi (fun c => (K.y c).1) K.lat (fun c s => (K.stabI c s).1) ∧ (∀ v ∈ badG (I.rec7 l Z), K.lev.Uloc v = KP.lev.Uloc v) ∧ ∀ (κ : K.lev.U) (κ' : KP.lev.U), κ.1 = κ'.1 → (∀ v ∈ Q, bc (prV (E := (I.rec7 l Z).host.E) v) κ.1 = 1) → K.lev.chi κ = KP.lev.chi κ' := by
  intro B X I hI hP l Z u a Q KP hQ hQ2 hR
  classical
  have hJ : gramP (I.rec7 l Z) = 1 := (spaces_in_coordinates I hI hP l Z).2.1
  have hQp : ∀ P ∈ I.Q a, P ∉ (∅ : Finset (HeightOneSpectrum (𝓞 B.host.E))) ∧ P ∉ (B.primes X).vGs ∧ conjPrime₂ P ∉ (∅ : Finset (HeightOneSpectrum (𝓞 B.host.E))) ∧ conjPrime₂ P ∉ (B.primes X).vGs ∧ conjPrime₂ P ∉ I.Q a := fun P hP => by
    obtain ⟨⟨-, h2, -, h4, h5⟩, -⟩ := (GlobalTheory.Mem.Col2.TwistPrimes.twist_primes_away I hI).2 u a P hP
    exact ⟨Finset.notMem_empty _, h2, Finset.notMem_empty _, h4, h5⟩
  have hconj : ∀ P ∈ uSG (∅ : Finset (HeightOneSpectrum (𝓞 B.host.E))) (uSG (B.primes X).vGs (I.Q a)),
      conjPrime₂ P ∉ uSG (∅ : Finset (HeightOneSpectrum (𝓞 B.host.E))) (uSG (B.primes X).vGs (I.Q a)) := by
    intro P hP hc
    simp only [uSG, Finset.empty_union, Finset.mem_union] at hP hc
    rcases hP with hP | hP
    · have hs := (levOk_base B X).split P (by simp [uSG, hP])
      rcases hc with hc | hc
      · exact hs (by simp [uSG, hc])
      · exact (hQp _ hc).2.2.2.1 (by rw [rlh_conjP_conjP]; exact hP)
    · rcases hc with hc | hc
      · exact (hQp P hP).2.2.2.1 hc
      · exact (hQp P hP).2.2.2.2 hc
  have hex : ∀ c : (I.stX a).Cl, ∃ g, IsPtOf B.sp.cm g ((I.stX a).rep c).1.1 := fun c =>
    PtExist.exists_isPtOf_cm B.sp.cm _ ∅ (B.primes X).vGs (I.Q a) _ (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
      (Finset.disjoint_left.2 fun P h1 h2 => (hQp P h2).2.1 h1) hconj
  choose y hy using hex
  have hy1 : ∀ c, IsPtOf B.sp.cm (y c * (1 * 1)) ((I.stX a).rep c).1.1 := fun c => by rw [mul_one, mul_one]; exact hy c
  let d : I.Q a → B.host.E := fun P => ((qOf P.1 : ℕ) : B.host.E) ^ 1
  choose N hN using fun P : I.Q a => exists_dep_eq_exp P.1 1
  have hd : ∀ P, d P ≠ 0 := fun P => pow_ne_zero _ qOf_ne_zero
  have hdN : ∀ P : I.Q a, P.1.valuation B.host.E (d P) ≤ WithZero.exp (-(N P : ℤ)) := fun P => (hN P).le
  have hΘ : ∀ (P : I.Q a) (g : ↥(GLint B.host.E (B.R.N B.R.m - 1) P.1)), lqPrinc P.1 (N P) (g : Sp B.host.E (B.R.N B.R.m - 1) ≃ₗ[B.host.E] Sp B.host.E (B.R.N B.R.m - 1)) → ∃ h : g ∈ (levQX B.R I.sel (I.tup a) P).H, (levQX B.R I.sel (I.tup a) P).lam ⟨g, h⟩ = 1 := by
    intro P g hg
    have hk : g ∈ prinCong (B.R.N B.R.m - 1) P.1 1 := mem_prinCong_of_sm g (sm_of_lqPrinc (hN P) hg)
    have h1 : redGL (B.R.N B.R.m - 1) P.1 g = 1 := redGL_of_prinCong one_pos hk
    have hm : g ∈ (levQX B.R I.sel (I.tup a) P).H := by
      rw [mem_levQX, h1]; exact one_mem _
    refine ⟨hm, ?_⟩
    rw [levQX_lam]
    have e : (⟨redGL (B.R.N B.R.m - 1) P.1 g, hm⟩ : (rowTyQ B.R (I.tup a : Chr B.fields.F B.fields.E B.fields.K) (QE I.sel (I.tup a : Chr B.fields.F B.fields.E B.fields.K)) P).H) = 1 := Subtype.ext h1
    rw [e, map_one]
  let gm : ∀ c, (I.stX a).Stab c →* UF B.host.E (B.R.N B.R.m - 1) := fun c => (MonoidHom.fst _ _).comp (Subgroup.subtype _)
  let ψ := topChi B.embLL KP.lev.U 1 (levQX B.R I.sel (I.tup a)) d hd N hdN hΘ
  obtain ⟨hU, hχ⟩ := memberLevel_read I hI l Z u KP hR
  have hU1 : ∀ x ∈ UAd B.sp.cm (B.R.N B.R.m - 1), x ∈ KP.lev.U ↔ (1 : GL (Fin (B.R.N B.R.m - 1)) (AfE B.host.F B.host.E))⁻¹ * x * 1 ∈ levU B.sp.cm (B.R.N B.R.m - 1) ∅ (B.primes X).vGs (rowTyG I.Ch I.Ps).grp :=
    fun x hx => (hU x hx).trans (by rw [inv_one, one_mul, mul_one])
  have hψ : ∀ x : topU KP.lev.U 1 (levQX B.R I.sel (I.tup a)) d, (∀ P : I.Q a, rhoP B.host.F P.1 x.1 = 1) → ψ x = 1 :=
    (topChi_finite_order_and_trivial _ _ B.fields.K _ _ B.embLL KP.lev.U 1 (levQX B.R I.sel (I.tup a)) d hd N hdN hΘ).2
  have hQv : ∀ v, v ∈ Q ↔ ∃ P ∈ I.Q a, P.under (𝓞 B.host.F) = v := hQ
  have hTQ : ∀ v ∈ Q, ((1 : ℕ) : 𝓞 (I.rec7 l Z).host.F) ∉ v.asIdeal := fun v _ h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [Nat.cast_one] at h; exact h))
  have hLbE : KP.lev.Lb = baseLb B.fields.E (B.R.N B.R.m - 1) ∅ := by
    rw [show baseLb B.fields.E (B.R.N B.R.m - 1) ∅ = stdLat B.fields.E (B.R.N B.R.m - 1) from RowTie.L_empty _]
    ext x
    constructor
    · intro h
      exact (mem_stdLat x).2 fun j => let ⟨r, hr, _⟩ := (hR.lb x).1 h j; ⟨r, hr.symm⟩
    · intro h
      exact (hR.lb x).2 fun j => let ⟨r, hr⟩ := (mem_stdLat x).1 h j; ⟨r, hr.symm, fun _ => one_dvd r⟩
  have hlatS : ∀ x : Fin (B.R.N B.R.m - 1) → (I.rec7 l Z).host.E ⊗[(I.rec7 l Z).host.F] FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F, x ∈ latS (F := (I.rec7 l Z).host.F) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F) (tensInt (F := (I.rec7 l Z).host.F) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F) (intOE (I.rec7 l Z).host.E) (intAd (I.rec7 l Z).host.F)) KP.lev.Lb ↔ ((1 : GL (Fin (B.R.N B.R.m - 1)) (AfE (I.rec7 l Z).host.F (I.rec7 l Z).host.E))⁻¹ : GL (Fin (B.R.N B.R.m - 1)) (AfE (I.rec7 l Z).host.F (I.rec7 l Z).host.E)).1 *ᵥ x ∈ latS (F := (I.rec7 l Z).host.F) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F) (tensInt (F := (I.rec7 l Z).host.F) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F) (intOE (I.rec7 l Z).host.E) (intAd (I.rec7 l Z).host.F)) (baseLb (I.rec7 l Z).host.E (B.R.N B.R.m - 1) ∅) := fun x => by
    rw [hLbE, inv_one, Units.val_one, Matrix.one_mulVec]
    exact Iff.rfl
  have hinj := fun c c' γ h θ e => orbit_inj I.Ch I.sel (I.tup a) I.Ps c c' γ h θ e
  obtain ⟨C', hLb, hCU, hloc, hchi, hy', hst⟩ := exists_clsG_top B.host.F B.host.E B.fields.K B.sp.cm (B.R.N B.R.m - 1) ∅ (B.primes X).vGs (I.Q a)
    (gramP (I.rec7 l Z)) 1 (I.rec7 l Z).R.f (badG (I.rec7 l Z)) KP.lev Q (rowTyG I.Ch I.Ps) (levQX B.R I.sel (I.tup a)) 1 d hd N hdN hΘ 1 1
    (I.stX a).Cl (fun c => ((I.stX a).rep c).1.1) y (I.stX a).Stab (fun c => ((I.stX a).rep c).1.1.deco.1.N) gm ψ hJ
    hQv hTQ hQp (fun _ => rfl) (one_mem _) (fun _ => map_one _) (one_mem _) hU1 hlatS hy1 hinj
    (fun p => orbit_surj I.Ch I.sel (I.tup a) I.Ps p) (fun c => (RowTie.L_empty _).symm)
    (fun c s t e => by
      letI := (I.stX a).actD c.1
      have h1 := MulAction.mem_stabilizer_iff.1 (s⁻¹ * t).2
      have e' : s.1.1 = t.1.1 := e
      have h2 : (I.stX a).gam c.1 (s⁻¹ * t).1 = 1 := by
        show ufGL B.fields.E (B.R.N B.R.m - 1) (s.1⁻¹ * t.1).1 = 1
        rw [Prod.fst_mul, Prod.fst_inv, e', inv_mul_cancel, map_one]
      have h3 := (l.per u a).step.stab_inj c.1 _ _ h1 h2
      exact inv_mul_eq_one.1 (Subtype.ext h3))
    (fun c γ => (exists_congr fun s => Iff.rfl).trans (stab_iff I.Ch I.sel (I.tup a) I.Ps c γ)) hψ
  let K : ClassesAtPrimes (I.fm l u a) (badQ (I.rec7 l Z) Q) :=
    { lev := C'.lev, y := C'.y, y_bij := C'.y_bij, lat := fun c => ((I.stX a).rep c).1.1.deco.1.N, y_lat := C'.y_lat,
      lat_fin := fun c => (Module.Finite.iff_fg (R := 𝓞 (I.rec7 l Z).host.E)
        (M := Fin ((I.rec7 l Z).R.N (I.rec7 l Z).R.m - 1) → (I.rec7 l Z).host.E)).2 ((I.stX a).rep c).1.1.deco.2.lat.fg, stabI := C'.stabI, stabI_inj := C'.stabI_inj, stabI_range := C'.stabI_range }
  have hxU : ∀ x : KP.lev.U, (x.1 : GL (Fin (B.R.N B.R.m - 1)) (AfE B.host.F B.host.E)) ∈ UAd B.sp.cm (B.R.N B.R.m - 1) := fun x => by
    have eU : UPts (sigD (I.rec7 l Z)) (gramP (I.rec7 l Z)) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F) =
        UAd B.sp.cm (B.R.N B.R.m - 1) := by rw [hJ]; rfl
    exact eU ▸ ((KP.lev.U_eq x.1).1 x.2).1
  have hfinP : ∃ m, 0 < m ∧ ∀ x : KP.lev.U, KP.lev.chi x ^ m = 1 := by
    obtain ⟨m, hm, hm'⟩ := levFam_chr_exp (rowTyG I.Ch I.Ps)
    refine ⟨m, hm, fun x => ?_⟩
    have h1 := (hU x.1 (hxU x)).1 x.2
    obtain ⟨hz, hr⟩ := (mem_levU _ _ _ _ _).1 h1
    rw [hχ x ⟨x.1, hz⟩ ⟨_, inv_mem hr⟩ rfl (inv_inv _).symm, ← map_pow, hm', map_one]
  have hχ' : ∀ (x : KP.lev.U) (z : J0 B.sp.cm (B.R.N B.R.m - 1) ∅) (h : (rowTyG I.Ch I.Ps).grp), z.1 = (1 : GL (Fin (B.R.N B.R.m - 1)) (AfE B.host.F B.host.E))⁻¹ * (show GL (Fin (B.R.N B.R.m - 1)) (AfE B.host.F B.host.E) from x.1) * 1 → redG B.sp.cm (B.R.N B.R.m - 1) ∅ (B.primes X).vGs z = h.1⁻¹ → KP.lev.chi x = Units.map (B.embLL : B.fields.K →* ℂ) ((rowTyG I.Ch I.Ps).chr h) :=
    fun x z h e e' => hχ x z h (by rw [e, inv_one, one_mul, mul_one]) e'
  refine ⟨K, hLb, ?_, ?_, fun v hv => hloc v fun hvQ => ?_, ?_⟩
  · obtain ⟨m1, hm1, hm1'⟩ := hfinP
    obtain ⟨m2, hm2, hm2'⟩ := (topChi_finite_order_and_trivial _ _ B.fields.K _ _ B.embLL KP.lev.U 1 (levQX B.R I.sel (I.tup a)) d hd N hdN hΘ).1
      (fun P => levQX_root (R := B.R) I.sel (I.tup a) P)
    refine ⟨m1 * m2, Nat.mul_pos hm1 hm2, fun κ => ?_⟩
    show C'.lev.chi κ ^ (m1 * m2) = 1
    have hκ : κ.1 ∈ topU KP.lev.U 1 (levQX B.R I.sel (I.tup a)) d := hCU ▸ κ.2
    have e1 : KP.lev.chi ⟨κ.1, topU_le _ _ _ _ hκ⟩ ^ (m1 * m2) = 1 := by rw [pow_mul, hm1', one_pow]
    have e2 : ψ ⟨κ.1, hκ⟩ ^ (m1 * m2) = 1 := by rw [mul_comm, pow_mul, hm2', one_pow]
    have e : C'.lev.chi κ = KP.lev.chi ⟨κ.1, topU_le _ _ _ _ hκ⟩ * ψ ⟨κ.1, hκ⟩ := hchi κ _ _ rfl rfl
    rw [e, mul_pow, e1, e2, one_mul]
  · refine ⟨fun x => ?_, fun c => rfl, fun c => ?_, fun c x q hq => ?_, fun c x κ hκ hq => ?_, fun c s => (hst c s).trans rfl⟩
    · show x ∈ C'.lev.Lb ↔ _
      rw [hLb]
      exact hR.lb x
    · show IsPtOf B.sp.cm (C'.y c).1 _
      rw [hy' c]
      exact hy c
    · show x ∈ C'.lev.U ↔ _
      rw [hCU, lev_iff]
      exact mem_topU_iff _ _ B.fields.K B.sp.cm _ ∅ (B.primes X).vGs (I.Q a) (rowTyG I.Ch I.Ps) (levQX B.R I.sel (I.tup a)) d hd N hdN hΘ
        KP.lev.U 1 1 (y c) x _ q (one_mem _) (fun _ => map_one _) (one_mem _) hU1 (hy1 c) (by rw [mul_one, mul_one, ← hy' c]; exact hq)
    · have k1 : κ.1 = 1 := Subtype.ext ((toGLm B.fields.E (B.R.N B.R.m - 1)).injective (hκ.trans (map_one _).symm))
      have hκ' : ((I.stX a).act c.1 κ ((I.stX a).rep c)).1.1 = ((1, κ.2.1.1, κ.2.2.1) : UF B.host.E (B.R.N B.R.m - 1) × GLG B.host.E (B.R.N B.R.m - 1) (B.primes X).vGs × GLQ B.host.E (B.R.N B.R.m - 1) (I.Q a)) • ((I.stX a).rep c).1.1 := by
        rw [← k1]; rfl
      have hx : x.1 ∈ topU KP.lev.U 1 (levQX B.R I.sel (I.tup a)) d := hCU ▸ x.2
      have h1 := chi_mul_topChi_moved _ _ B.fields.K B.sp.cm _ ∅ (B.primes X).vGs (I.Q a) (rowTyG I.Ch I.Ps) (levQX B.R I.sel (I.tup a)) d hd N hdN hΘ
        B.embLL KP.lev.U KP.lev.chi 1 1 (y c) ((I.stX a).rep c).1.1 (one_mem _) (fun _ => map_one _) (one_mem _) hχ' ⟨x.1, hx⟩ κ.2.1 κ.2.2 (hy1 c)
        (by rw [mul_one, mul_one, ← hy' c, ← hκ']; exact hq)
      show ((C'.lev.chi x : ℂˣ) : ℂ) = _
      rw [hchi x ⟨x.1, topU_le _ _ _ _ hx⟩ ⟨x.1, hx⟩ rfl rfl]
      exact congrArg Units.val h1
  · obtain ⟨j, hj⟩ : ∃ j, ((I.rec7 l Z).host.g j : 𝓞 (I.rec7 l Z).host.F) ∈ v.asIdeal := by
      rcases hv with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    exact (hQ2 v hvQ).2 j hj
  · intro κ κ' e hκQ
    show C'.lev.chi κ = KP.lev.chi κ'
    have hκ : κ.1 ∈ topU KP.lev.U 1 (levQX B.R I.sel (I.tup a)) d := hCU ▸ κ.2
    have e4 : C'.lev.chi κ = KP.lev.chi κ' * ψ ⟨κ.1, hκ⟩ := hchi κ κ' ⟨κ.1, hκ⟩ e rfl
    have e5 : ψ ⟨κ.1, hκ⟩ = 1 := hψ ⟨κ.1, hκ⟩ fun P => by
      have hv : P.1.under (𝓞 B.host.F) ∈ Q := (hQv _).2 ⟨P.1, P.2, rfl⟩
      have h1 := hκQ _ hv
      exact (localComponent_congr rfl (h1.trans (map_one _).symm)).trans (map_one _)
    rw [e4, e5]
    exact mul_one _
end GlobalTheory.Mem.Col2.TC
