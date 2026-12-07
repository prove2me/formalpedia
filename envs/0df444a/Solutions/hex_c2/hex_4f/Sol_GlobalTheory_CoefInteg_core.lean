-- Prove2me | solution 1 for GlobalTheory.CoefInteg.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:03:05.817598+00:00
-- url     : https://prove2.me/submissions/3e73701b-cae9-4cee-8815-1080527fca7b

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_82.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSeriesSummableOnCovolumeDomain
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_68.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyWeilMatrixCoeffFinitePointInvariant
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_4e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableMatrixCoeffAdelicIsotropicPart
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_CoefInteg_exists_coords_all
import Theorems.hex_2b.hex_22.Thm_P2M_GlobalTheory_CoefInteg_prod_bound__4aefd12607d8
import Theorems.hex_73.hex_70.Thm_GlobalTheory_CoefInteg_coef_level
import Theorems.hex_a5.hex_a5.Thm_GlobalTheory_CoefInteg_coef_rel
import Theorems.hex_8e.hex_39.Thm_GlobalTheory_CoefInteg_norm_coef_le
import Theorems.hex_ad.hex_22.Thm_GlobalTheory_CoefInteg_continuous_coef
import Theorems.hex_51.hex_92.Thm_GlobalTheory_CoefInteg_integrable_of_translates
import Theorems.hex_ba.hex_20.Thm_GlobalTheory_CoefInteg_exists_nsmul_compact
import Theorems.hex_2a.hex_68.Thm_GlobalTheory_CoefInteg_eq_nsmul_of_parts
import Theorems.hex_98.hex_af.Thm_GlobalTheory_CoefInteg_psi_nsmul_lat
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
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
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_b3.hex_b1.Thm_GlobalTheory_LatFinGen_latO_finitely_generated
import Theorems.hex_17.hex_6a.Thm_GlobalTheory_LatLevel_level_of_generators
import Theorems.hex_01.hex_6b.Thm_GlobalTheory_LatLevel_mem_finSat
import Theorems.hex_6e.hex_c8.Thm_GlobalTheory_LatOpen_isOpen_nsmul_latO
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_e6.hex_1a.Thm_GlobalTheory_OrientedHeis_symplO_skew
import Theorems.hex_d3.hex_8c.Thm_GlobalTheory_OrientedHeis_theta_bounded
import Theorems.hex_4d.hex_8b.Thm_GlobalTheory_OrientedHeis_theta_dLine
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_PlaceModel_isSelfDualC_latFrame
import Theorems.hex_60.hex_d2.Thm_GlobalTheory_PlaceModel_symplO_skew
import Theorems.hex_f6.hex_e8.Thm_GlobalTheory_Size_measure_dom
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_6e.hex_ec.Thm_GlobalTheory_SplitScalar_symplO_skew
import Theorems.hex_76.hex_ec.Thm_GlobalTheory_SymplecticOrthogonalSesquilinear_symplO_alt
import Theorems.hex_3e.hex_cc.Thm_GlobalTheory_TwFour_coef_level
import Theorems.hex_5f.hex_2e.Thm_GlobalTheory_TwFour_coef_rel
import Theorems.hex_a5.hex_12.Thm_GlobalTheory_TwFour_isoPart_map_eq_zero
import Theorems.hex_00.hex_40.Thm_GlobalTheory_TwFour_norm_coef_le
import Theorems.hex_41.hex_11.Thm_GlobalTheory_TwFour_summable_norm_of_lattice
import Theorems.hex_50.hex_40.Thm_GlobalTheory_TwFour_symplO_isoPart_pair
import Theorems.hex_a3.hex_3e.Thm_GlobalTheory_WeilVacMove_symplO_skew
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoefInteg
open GlobalTheory.OrientedHeis GlobalTheory.FockCompare
open GlobalTheory.Ker (ipO)
set_option synthInstance.maxHeartbeats 100000
namespace GlobalTheory.CoefInteg
theorem _root_.solution (D : D7) (V W S : HSp D) (hS : S.gram = 1) (C C' : Matrix (Fin V.rank) (Fin S.rank) D.host.E)
    (h1 : adj D C * V.gram * C' = 1) (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1))
    (μ : Measure (Mx D W.rank S.rank)) (hμ : μ.IsAddHaarMeasure) (μV : Measure (WO V W)) (𝓕V : Set (WO V W))
    (hμV : μV.IsAddHaarMeasure) (h𝓕V : IsAddFundamentalDomain (ratL W V) 𝓕V μV) (F G : WO V W → ℂ)
    (hF : IsThetaFunO ψ V W F) (hG : IsThetaFunO ψ V W G) :
    Integrable (fun y : Mx D W.rank S.rank => ∫ w in 𝓕V, heisO ψ V W (isoPart V W C y) F w * star (G w) ∂μV) μ := by
  classical
  obtain ⟨θ, hθ⟩ := hψ.2.1
  obtain ⟨i1, i2, i3, i4, i5, K, hK, hKc⟩ := GlobalTheory.AdelicMatrixLattice.lattice D W S
  haveI : IsTopologicalAddGroup (WO S W) := i1
  haveI : LocallyCompactSpace (WO S W) := i2
  haveI : SecondCountableTopology (WO S W) := i3
  haveI : T2Space (WO S W) := i4
  haveI : BorelSpace (WO S W) := ⟨rfl⟩
  haveI := hμ
  have : IsFiniteMeasure (μV.restrict 𝓕V) := isFiniteMeasure_restrict.2 (GlobalTheory.Size.measure_dom hμV h𝓕V).2
  let Dh : WO S W →+ WO V W :=
    { toFun := isoPart V W C', map_zero' := Matrix.zero_mul _, map_add' := fun a b => Matrix.add_mul a b _ }
  have hAc : Continuous (isoPart V W C) := Continuous.matrix_mul continuous_id continuous_const
  have hDc : Continuous (isoPart V W C') := Continuous.matrix_mul continuous_id continuous_const
  have hpair : ∀ a b : WO S W, symplO V W (isoPart V W C' a) (isoPart V W C b) = symplO S W a b := fun a b => by
    rw [GlobalTheory.SplitScalar.symplO_skew V W (isoPart V W C b) (isoPart V W C' a),
      GlobalTheory.TwFour.symplO_isoPart_pair V W S hS C C' h1 b a, GlobalTheory.SplitScalar.symplO_skew S W b a]

  obtain ⟨UF, hUF, hUFf⟩ := hF.level
  obtain ⟨UG, hUG, hUGf⟩ := hG.level
  let U₀ : AddSubgroup (WO S W) := (UF ⊓ UG).comap Dh
  have hU₀ : IsOpen (U₀ : Set (WO S W)) := (hUF.inter hUG).preimage hDc
  have hfix : ∀ v ∈ U₀, v.map (infPart D) = 0 →
      heisO ψ V W (isoPart V W C' v) F = F ∧ heisO ψ V W (isoPart V W C' v) G = G := fun v hv hv0 => by
    have h0 := GlobalTheory.TwFour.isoPart_map_eq_zero (infPart D) V W C' hv0
    have hv' : Dh v ∈ UF ⊓ UG := hv
    exact ⟨hUFf _ hv'.1 h0, hUGf _ hv'.2 h0⟩
  let T : WO S W → (WO V W → ℂ) → (WO V W → ℂ) → ℂ := fun w f g => ipO μV 𝓕V (heisO ψ V W (isoPart V W C w) f) g
  have hsupp : ∀ w, T w F G ≠ 0 → ∀ v ∈ U₀, v.map (infPart D) = 0 → ψ (symplO S W v w) = 1 := fun w hw v hv hv0 => by
    obtain ⟨h₁, h₂⟩ := hfix v hv hv0
    have h := coef_level hψ hμV h𝓕V hF hG (isoPart V W C w) _ h₁ h₂
    rw [hpair] at h
    exact mul_right_cancel₀ hw (h.symm.trans (one_mul _).symm)

  have hSd := GlobalTheory.PlaceModel.isSelfDualC_latFrame S
  have hWd := GlobalTheory.PlaceModel.isSelfDualC_latFrame W
  let L : AddSubgroup (WO S W) := latO S W (GlobalTheory.PlaceModel.latFrame S : Set (Fin S.rank → D.host.E))
    (GlobalTheory.PlaceModel.latFrame W : Set (Fin W.rank → D.host.E)) fun _ => True
  obtain ⟨N, hN, hNU⟩ := (GlobalTheory.LatLevel.level_of_generators D S W _ _ hSd hWd
    (GlobalTheory.LatFinGen.latO_finitely_generated D S W _ _ hSd hWd)).1 U₀ hU₀
  let P₀ : AddSubgroup (WO S W) := GlobalTheory.LatLevel.finSat L
  have hP₀ : IsOpen (P₀ : Set (WO S W)) := by
    convert GlobalTheory.LatOpen.isOpen_nsmul_latO D S W _ _ hSd hWd 1 one_pos using 1
    exact Set.ext fun x => GlobalTheory.LatLevel.mem_finSat _ x
  have hreal : ∀ x : WO S W, x.map (finPart D) = 0 → x ∈ P₀ := fun x hx =>
    (GlobalTheory.LatLevel.mem_finSat _ x).2 ⟨0, L.zero_mem, by simpa using hx⟩
  obtain ⟨M, hM, hMK⟩ := exists_nsmul_compact P₀ hP₀ hreal hK
  let Q : AddSubgroup (WO S W) := GlobalTheory.LatLevel.finSat (L.map (nsmulAddMonoidHom (N * M)))
  have hQ : IsOpen (Q : Set (WO S W)) := by
    convert GlobalTheory.LatOpen.isOpen_nsmul_latO D S W _ _ hSd hWd (N * M) (mul_pos hN hM) using 1
    refine Set.ext fun x => (GlobalTheory.LatLevel.mem_finSat _ x).trans ⟨?_, ?_⟩
    · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
      exact ⟨l, hl, by simpa using h⟩
    · rintro ⟨l, hl, h⟩
      exact ⟨(N * M) • l, ⟨l, hl, rfl⟩, by simpa using h⟩

  have hkey : ∀ (y : Matrix (Fin W.rank) (Fin S.rank) D.host.E) (k : WO S W), k ∈ K → T (ratW W S y + k) F G ≠ 0 →
      ∀ v ∈ Q, v.map (infPart D) = 0 → ψ (symplO S W v (ratW W S y)) = 1 := by
    intro y k hk hne v hv hv0
    obtain ⟨_, ⟨l, hl, rfl⟩, hvl⟩ := (GlobalTheory.LatLevel.mem_finSat _ v).1 hv
    have hv' : v = (N * M) • l := eq_nsmul_of_parts hv0 (GlobalTheory.SplitScalar.latO_fin hl) hvl
    subst hv'
    have hA : ψ (symplO S W (N • M • l) (ratW W S y + k)) = 1 :=
      hsupp _ hne _ (hNU _ (L.nsmul_mem hl M)) (GlobalTheory.SplitScalar.latO_fin (L.nsmul_mem (L.nsmul_mem hl M) N))
    obtain ⟨l₁, hl₁, hk₁⟩ := (GlobalTheory.LatLevel.mem_finSat _ _).1 (hMK k hk)
    have hB : ψ (symplO S W (N • M • l) k) = 1 := psi_nsmul_lat hψ hSd hWd hl hl₁ N M hk₁
    rw [(GlobalTheory.SymplecticOrthogonalSesquilinear.symplO_alt D S W).2.1, ψ.map_add_eq_mul, hB, mul_one] at hA
    rw [← smul_smul]
    exact hA

  obtain ⟨n, b, ℓ, hb, hchar, hℓc, hℓa, hinj, hint⟩ := exists_coords_all ψ hψ S W Q hQ
  let Ldir : Fin n → ℝ →+ WO V W := fun i => Dh.comp (b i)
  have hL : ∀ i, Formalism.L2.Theta.IsRealDir W V (Ldir i) := fun i =>
    ⟨hDc.comp (hb i).1, fun t => GlobalTheory.TwFour.isoPart_map_eq_zero (finPart D) V W C' ((hb i).2 t)⟩
  have hc : ∀ w i (t : ℝ), ψ (symplO V W (Ldir i t) (isoPart V W C w)) =
      Complex.exp (t * (2 * Real.pi * Complex.I * (ℓ w i : ℝ))) := fun w i t => by
    show ψ (symplO V W (isoPart V W C' (b i t)) (isoPart V W C w)) = _
    rw [hpair]
    exact hchar w i t
  have hrel : ∀ i f g w, IsThetaFunO ψ V W f → IsThetaFunO ψ V W g →
      |ℓ w i| * ‖T w f g‖ ≤ ‖T w (dLine ψ V W (Ldir i) f) g‖ + ‖T w f (dLine ψ V W (Ldir i) g)‖ := by
    intro i f g w hf hg
    have h := coef_rel hψ hθ (hL i) hμV h𝓕V hf hg (isoPart V W C w) _ (hc w i)
    have h2 := congrArg norm h
    rw [norm_mul] at h2
    have h3 : ‖2 * Real.pi * Complex.I * ((ℓ w i : ℝ) : ℂ)‖ = 2 * Real.pi * |ℓ w i| := by
      simp [abs_of_pos Real.pi_pos]
    rw [h3] at h2
    have h4 := norm_sub_le (-T w (dLine ψ V W (Ldir i) f) g) (T w f (dLine ψ V W (Ldir i) g))
    rw [norm_neg] at h4
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hn : 0 ≤ |ℓ w i| * ‖T w f g‖ := by positivity
    calc |ℓ w i| * ‖T w f g‖ ≤ 2 * Real.pi * (|ℓ w i| * ‖T w f g‖) := le_mul_of_one_le_left hn hpi
      _ = ‖-T w (dLine ψ V W (Ldir i) f) g - T w f (dLine ψ V W (Ldir i) g)‖ := by rw [← mul_assoc]; exact h2
      _ ≤ _ := h4
  have hbd : ∀ f g, IsThetaFunO ψ V W f → IsThetaFunO ψ V W g → ∃ c, ∀ w, ‖T w f g‖ ≤ c := fun f g hf hg => by
    obtain ⟨a, ha⟩ := theta_bounded hψ hf
    obtain ⟨a', ha'⟩ := theta_bounded hψ hg
    exact ⟨a * a' * (μV.restrict 𝓕V).real Set.univ, fun w => norm_coef_le hψ ha ha' _⟩
  obtain ⟨Cb, hCb⟩ := prod_bound₂ (IsThetaFunO ψ V W) (fun i => dLine ψ V W (Ldir i))
    (fun i f hf => theta_dLine hθ hψ (hL i) hf) T hbd ℓ hrel Finset.univ F G hF hG
  have hCb0 : 0 ≤ Cb := le_trans (by positivity) (hCb 0)

  choose Mi hMi using fun i => hK.exists_bound_of_continuousOn (hℓc i).continuousOn
  let A : ℝ := ∏ i, (2 * (1 + Mi i ^ 2))
  have hA0 : 0 ≤ A := Finset.prod_nonneg fun i _ => by positivity
  have hfac : ∀ (a c m : ℝ), |c| ≤ m → 1 + (a - c) ^ 2 ≤ 2 * (1 + m ^ 2) * (1 + a ^ 2) := by
    intro a c m hcm
    have h1 : c ^ 2 ≤ m ^ 2 := sq_le_sq' (abs_le.1 hcm).1 (abs_le.1 hcm).2
    nlinarith [sq_nonneg (a + c), sq_nonneg a, sq_nonneg c, mul_nonneg (sq_nonneg a) (sq_nonneg m)]
  have hPpos : ∀ y : Matrix (Fin W.rank) (Fin S.rank) D.host.E, 0 < ∏ i, (1 + ℓ (ratW W S y) i ^ 2) := fun y =>
    Finset.prod_pos fun i _ => by positivity
  let Bd : Matrix (Fin W.rank) (Fin S.rank) D.host.E → ℝ := fun y =>
    if ∃ k ∈ K, T (ratW W S y + k) F G ≠ 0 then A * Cb / ∏ i, (1 + ℓ (ratW W S y) i ^ 2) else 0
  have hBd0 : ∀ y, 0 ≤ Bd y := fun y => by
    simp only [Bd]
    split_ifs
    · exact div_nonneg (mul_nonneg hA0 hCb0) (hPpos y).le
    · exact le_rfl
  have hBd : ∀ y k, k ∈ K → ‖T (ratW W S y + k) F G‖ ≤ Bd y := by
    intro y k hk
    by_cases h0 : T (ratW W S y + k) F G = 0
    · rw [h0, norm_zero]
      exact hBd0 y
    · simp only [Bd]
      rw [if_pos ⟨k, hk, h0⟩, le_div_iff₀ (hPpos y)]
      have hx := hCb (ratW W S y + k)
      have hprod : ∏ i, (1 + ℓ (ratW W S y) i ^ 2) ≤ A * ∏ i, (1 + ℓ (ratW W S y + k) i ^ 2) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
        have e : ℓ (ratW W S y) i = ℓ (ratW W S y + k) i - ℓ k i := by rw [hℓa]; ring
        rw [e]
        have := hMi i k hk
        rw [Real.norm_eq_abs] at this
        exact hfac _ _ _ this
      calc ‖T (ratW W S y + k) F G‖ * ∏ i, (1 + ℓ (ratW W S y) i ^ 2)
          ≤ ‖T (ratW W S y + k) F G‖ * (A * ∏ i, (1 + ℓ (ratW W S y + k) i ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ = A * ((∏ i, (1 + ℓ (ratW W S y + k) i ^ 2)) * ‖T (ratW W S y + k) F G‖) := by ring
        _ ≤ A * Cb := mul_le_mul_of_nonneg_left hx hA0
  have : Countable (Matrix (Fin W.rank) (Fin S.rank) D.host.E) :=
    (Module.finBasis ℚ (Matrix (Fin W.rank) (Fin S.rank) D.host.E)).equivFun.injective.countable
  have hsum : Summable fun y => ‖((Bd y : ℝ) : ℂ)‖ := by
    refine GlobalTheory.TwFour.summable_norm_of_lattice (fun y => ((Bd y : ℝ) : ℂ)) (fun y => ℓ (ratW W S y)) hinj
      (fun y hy => ?_) (A * Cb) (fun y => ?_)
    · have hc' : ∃ k ∈ K, T (ratW W S y + k) F G ≠ 0 := by
        by_contra hcon
        apply hy
        simp only [Bd, if_neg hcon, Complex.ofReal_zero]
      obtain ⟨k, hk, hne⟩ := hc'
      exact hint y (hkey y k hk hne)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hBd0 y)]
      simp only [Bd]
      split_ifs
      · rw [mul_div_cancel₀ _ (hPpos y).ne']
      · rw [mul_zero]
        exact mul_nonneg hA0 hCb0
  have hneg : ∀ y : Matrix (Fin W.rank) (Fin S.rank) D.host.E, ratW W S (-y) = -ratW W S y := fun y =>
    Matrix.map_neg _ (fun a => map_neg (incA D) a) y
  have key := integrable_of_translates μ (fun y : Matrix (Fin W.rank) (Fin S.rank) D.host.E => -ratW W S y) K hK
    (fun x => ?_) (fun y => T y F G) (continuous_coef hψ hμV h𝓕V hF hG hAc)
    (fun y => ‖((Bd y : ℝ) : ℂ)‖) (fun y x hx => ?_) hsum
  · exact key
  · obtain ⟨γ, hγ, hk⟩ := hKc x
    obtain ⟨y, rfl⟩ := hγ
    refine ⟨-y, ?_⟩
    show -ratW W S (-y) + x ∈ K
    rw [hneg, neg_neg]
    exact hk
  · have h := hBd y (-ratW W S y + x) hx
    rw [← add_assoc, add_neg_cancel, zero_add] at h
    refine h.trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
end GlobalTheory.CoefInteg
