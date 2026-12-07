-- Prove2me | solution 1 for GlobalTheory.TwFour.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:14:34.013286+00:00
-- url     : https://prove2.me/submissions/3f28ebd2-3ca1-4e42-ab57-7f114a51575b

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfCoefficientsSeparatingCharactersEqZero
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_e0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SymplecticAdelicFormBiadditiveAlternatingRationa
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_82.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSeriesSummableOnCovolumeDomain
import Theorems.hex_da.hex_99.Thm_GlobalTheory_TwFour_hasSum_coefficients
import Theorems.hex_41.hex_11.Thm_GlobalTheory_TwFour_summable_norm_of_lattice
import Theorems.hex_2e.hex_69.Thm_GlobalTheory_TwFour_prod_bound
import Theorems.hex_5f.hex_2e.Thm_GlobalTheory_TwFour_coef_rel
import Theorems.hex_3e.hex_cc.Thm_GlobalTheory_TwFour_coef_level
import Theorems.hex_00.hex_40.Thm_GlobalTheory_TwFour_norm_coef_le
import Theorems.hex_52.hex_05.Thm_GlobalTheory_TwFour_exists_coords
import Theorems.hex_50.hex_40.Thm_GlobalTheory_TwFour_symplO_isoPart_pair
import Theorems.hex_34.hex_37.Thm_GlobalTheory_TwFour_symplO_isoPart_zero
import Theorems.hex_b5.hex_59.Thm_GlobalTheory_TwFour_symplOH_sub
import Theorems.hex_2f.hex_1f.Thm_GlobalTheory_TwFour_continuous_symplO_left
import Theorems.hex_a5.hex_12.Thm_GlobalTheory_TwFour_isoPart_map_eq_zero
import Theorems.hex_50.hex_f6.Thm_Formalism_DivisionValues_StepBAux_exists_coords
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0f.hex_0c.Thm_GlobalTheory_AdelicMatrixLattice_exists_coords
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
import Theorems.hex_e6.hex_1a.Thm_GlobalTheory_OrientedHeis_symplO_skew
import Theorems.hex_d3.hex_8c.Thm_GlobalTheory_OrientedHeis_theta_bounded
import Theorems.hex_4d.hex_8b.Thm_GlobalTheory_OrientedHeis_theta_dLine
import Theorems.hex_60.hex_d2.Thm_GlobalTheory_PlaceModel_symplO_skew
import Theorems.hex_98.hex_a0.Thm_GlobalTheory_RatAnnih_ratL_annihilator
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_6e.hex_ec.Thm_GlobalTheory_SplitScalar_symplO_skew
import Theorems.hex_76.hex_ec.Thm_GlobalTheory_SymplecticOrthogonalSesquilinear_symplO_alt
import Theorems.hex_7e.hex_ed.Thm_GlobalTheory_T_thetaRestrictIsotropicQuotient_wittTower_properties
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
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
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
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.OrientedHeis GlobalTheory.FockCompare
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwFour
variable {D : D7}
namespace GlobalTheory.TwFour
theorem _root_.solution (D : D7) (V V' W S : HSp D) (hS : S.gram = 1) (C C' : Matrix (Fin V.rank) (Fin S.rank) D.host.E)
    (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E) (hs : IsIsoSplit V V' C B) (h1 : adj D C * V.gram * C' = 1)
    (h0 : adj D C * V.gram * C = 0)
    (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (μ : Measure (Mx D W.rank S.rank))
    (𝓨 : Set (Mx D W.rank S.rank)) (hcov : IsCovolOne (ratMx D W.rank S.rank) μ 𝓨) (f : WO V W → ℂ)
    (hf : IsThetaFunO ψ V W f) :
    Summable (fun y : Matrix (Fin W.rank) (Fin S.rank) D.host.E =>
      ‖res V V' W C B μ 𝓨 (heisO ψ V W (isoPart V W C' (Matrix.map y (incA D))) f) 0‖) ∧
    HasSum (fun y : Matrix (Fin W.rank) (Fin S.rank) D.host.E =>
      res V V' W C B μ 𝓨 (heisO ψ V W (isoPart V W C' (Matrix.map y (incA D))) f) 0) (f 0) := by
  classical
  obtain ⟨θ, hθ⟩ := hψ.2.1
  obtain ⟨i1, i2, i3, i4, i5, K, hK, hKc⟩ := GlobalTheory.AdelicMatrixLattice.lattice D W S
  have i6 : BorelSpace (Mx D W.rank S.rank) := ⟨rfl⟩
  have hcov' := hcov
  obtain ⟨hμ, h𝓨, hvol⟩ := hcov
  have hfin : IsFiniteMeasure (μ.restrict 𝓨) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.one_lt_top⟩
  let Ah : Mx D W.rank S.rank →+ WO V W :=
    { toFun := isoPart V W C, map_zero' := Matrix.zero_mul _, map_add' := fun a b => Matrix.add_mul a b _ }
  have hAc : Continuous (isoPart V W C) := Continuous.matrix_mul continuous_id continuous_const
  have hmid : midPart V V' W B 0 = 0 := Matrix.zero_mul _
  have hres : ∀ g, res V V' W C B μ 𝓨 g 0 = ∫ a, g (isoPart V W C a) ∂(μ.restrict 𝓨) := fun g => by
    simp only [res, hmid, add_zero]
  obtain ⟨hH, -⟩ := GlobalTheory.T.thetaRestrictIsotropicQuotient_wittTower_properties D V V' W S.rank C B hs ψ hψ μ 𝓨 hcov'
  have hinv : ∀ g, IsThetaFunO ψ V W g → ∀ a, ∫ x, heisO ψ V W (isoPart V W C a) g (isoPart V W C x) ∂(μ.restrict 𝓨) =
      ∫ x, g (isoPart V W C x) ∂(μ.restrict 𝓨) := fun g hg a => by
    have := congrFun ((hH g hg).2.2.2 a) 0
    rwa [hres, hres] at this
  obtain ⟨U, hU, hlev⟩ := hf.level
  have hU' : IsOpen ((U.comap Ah : AddSubgroup (WO S W)) : Set (WO S W)) := hU.preimage hAc
  obtain ⟨n, b, ℓ, hb, hchar, hinj, hint⟩ := exists_coords ψ hψ S W (U.comap Ah) hU'
  let u : Matrix (Fin W.rank) (Fin S.rank) D.host.E → WO V W := fun y => isoPart V W C' (Matrix.map y (incA D))
  let T : Matrix (Fin W.rank) (Fin S.rank) D.host.E → (WO V W → ℂ) → ℂ :=
    fun y g => ∫ x, heisO ψ V W (u y) g (isoPart V W C x) ∂(μ.restrict 𝓨)
  have hpair : ∀ (a : Mx D W.rank S.rank) y, symplO V W (isoPart V W C a) (u y) = symplO S W a (ratW W S y) :=
    fun a y => symplO_isoPart_pair V W S hS C C' h1 a _
  let L : Fin n → ℝ →+ WO V W := fun i => Ah.comp (b i)
  have hL : ∀ i, Formalism.L2.Theta.IsRealDir W V (L i) := fun i =>
    ⟨hAc.comp (hb i).1, fun t => isoPart_map_eq_zero (finPart D) V W C ((hb i).2 t)⟩
  have hc : ∀ y i (t : ℝ), ψ (symplO V W (L i t) (u y)) =
      Complex.exp (t * (2 * Real.pi * Complex.I * (ℓ y i : ℝ))) := fun y i t => by
    refine Eq.trans ?_ (hchar y i t)
    exact congrArg ψ (hpair _ y)
  have hrel : ∀ i g y, IsThetaFunO ψ V W g → |ℓ y i| * ‖T y g‖ ≤ ‖T y (dLine ψ V W (L i) g)‖ := fun i g y hg => by
    have h := coef_rel (μ.restrict 𝓨) (isoPart V W C) hθ hψ (hL i) hAc hg (u y) _ (hc y i)
      (fun g' hg' t => hinv g' hg' (b i t))
    have h2 := congrArg norm h
    rw [norm_mul, norm_neg] at h2
    have h3 : ‖2 * Real.pi * Complex.I * (ℓ y i : ℂ)‖ = 2 * Real.pi * |ℓ y i| := by
      simp [abs_of_pos Real.pi_pos]
    rw [h3] at h2
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hn : 0 ≤ |ℓ y i| * ‖T y g‖ := by positivity
    calc |ℓ y i| * ‖T y g‖ ≤ 2 * Real.pi * (|ℓ y i| * ‖T y g‖) := le_mul_of_one_le_left hn hpi
      _ = ‖T y (dLine ψ V W (L i) g)‖ := by rw [← mul_assoc]; exact h2
  have hbd : ∀ g, IsThetaFunO ψ V W g → ∃ c, ∀ y, ‖T y g‖ ≤ c := fun g hg => by
    obtain ⟨c, hc'⟩ := theta_bounded hψ hg
    exact ⟨c * (μ.restrict 𝓨).real Set.univ, fun y => norm_coef_le (μ.restrict 𝓨) _ hψ hc' _⟩
  obtain ⟨Cb, hCb⟩ := prod_bound (IsThetaFunO ψ V W) (fun i => dLine ψ V W (L i))
    (fun i g hg => theta_dLine hθ hψ (hL i) hg) T hbd ℓ hrel Finset.univ f hf
  have hsupp : ∀ y, T y f ≠ 0 → ∀ i, ∃ k : ℤ, ℓ y i = k := fun y hy => hint y fun v hv hv0 => by
    have hfix : heisO ψ V W (isoPart V W C v) f = f := hlev _ hv (isoPart_map_eq_zero (infPart D) V W C hv0)
    have h := coef_level (μ.restrict 𝓨) (isoPart V W C) hψ hf (u y) (isoPart V W C v) hfix (fun g hg => hinv g hg v)
    have h' : ψ (symplO V W (u y) (isoPart V W C v)) = 1 :=
      mul_right_cancel₀ hy (by rw [one_mul]; exact h.symm)
    rw [symplO_skew (isoPart V W C v) (u y), hpair, AddChar.map_neg_eq_inv, inv_eq_one] at h'
    exact h'
  have hsum : Summable fun y => ‖T y f‖ := summable_norm_of_lattice _ ℓ hinj hsupp Cb hCb
  let χ : Matrix (Fin W.rank) (Fin S.rank) D.host.E → Mx D W.rank S.rank → ℂ :=
    fun y a => ψ (symplO S W a (ratW W S y))
  have hterm : ∀ y, T y f = ∫ a in 𝓨, χ y a * f (isoPart V W C a) ∂μ := fun y => by
    refine integral_congr_ae (.of_forall fun a => ?_)
    have hu : u y = ratW W V (y * (adj D C' * V.gram)) := (Matrix.map_mul (L := y) (M := adj D C' * V.gram)).symm
    show ψ (symplOH V W (isoPart V W C a) (u y)) * f (isoPart V W C a + u y) = _
    rw [add_comm, hu, hf.quasi, ← hu, ← mul_assoc, ← ψ.map_add_eq_mul, ← sub_eq_add_neg, symplOH_sub, hpair]
  have hχ0 : ∀ y, (∀ x, χ y x = 1) → ∀ i, ℓ y i = 0 := fun y hy i => by
    by_contra hne
    have h := hchar y i (1 / (2 * ℓ y i))
    have h' : χ y (b i (1 / (2 * ℓ y i))) = 1 := hy _
    have e : (((1 / (2 * ℓ y i) : ℝ) : ℂ)) * (2 * Real.pi * Complex.I * (ℓ y i : ℝ)) = Real.pi * Complex.I := by
      have : (ℓ y i : ℂ) ≠ 0 := by exact_mod_cast hne
      push_cast
      field_simp
    rw [e, Complex.exp_pi_mul_I] at h
    have h2 : (1 : ℂ) = -1 := h'.symm.trans h
    norm_num at h2
  have hzero : ∀ x : Mx D W.rank S.rank, χ 0 x = 1 := fun x => by
    have e : ratW W S (0 : Matrix (Fin W.rank) (Fin S.rank) D.host.E) = 0 := Matrix.map_zero _ (map_zero _)
    have e2 : symplO S W x 0 = 0 := by
      have := (GlobalTheory.SymplecticOrthogonalSesquilinear.symplO_alt D S W).2.1 x 0 0
      rwa [add_zero, left_eq_add] at this
    show ψ (symplO S W x (ratW W S 0)) = 1
    rw [e, e2, ψ.map_zero_eq_one]
  have : Countable (Matrix (Fin W.rank) (Fin S.rank) D.host.E) :=
    (Module.finBasis ℚ (Matrix (Fin W.rank) (Fin S.rank) D.host.E)).equivFun.injective.countable
  have hF := hasSum_coefficients (Mx D W.rank S.rank) (ratL W S) K hK hKc
    (Matrix (Fin W.rank) (Fin S.rank) D.host.E) χ
    (fun y => hψ.1.1.comp (continuous_symplO_left S W _))
    (fun y x x' => by
      show ψ (symplO S W (x + x') _) = _
      rw [(GlobalTheory.SymplecticOrthogonalSesquilinear.symplO_alt D S W).1, ψ.map_add_eq_mul])
    (fun y y' x => by
      have e : ratW W S (y + y') = ratW W S y + ratW W S y' := Matrix.map_add _ (map_add _) _ _
      show ψ (symplO S W x (ratW W S (y + y'))) = _
      rw [e, (GlobalTheory.SymplecticOrthogonalSesquilinear.symplO_alt D S W).2.1, ψ.map_add_eq_mul])
    hzero (fun y x => hψ.1.2.1 _)
    (fun x => by
      refine Iff.trans ?_ (GlobalTheory.RatAnnih.ratL_annihilator D ψ hψ S W x)
      exact ⟨fun h _ ⟨y, hy⟩ => hy ▸ h y, fun h y => h _ ⟨y, rfl⟩⟩)
    (fun y hy => hinj (funext fun i => by rw [hχ0 y hy i, hχ0 0 hzero i]))
    μ 𝓨 hμ h𝓨 hvol (fun a => f (isoPart V W C a)) (hf.cont.comp hAc)
    (fun γ hγ x => by
      obtain ⟨g, rfl⟩ := hγ
      have hu : isoPart V W C (ratW W S g) = ratW W V (g * (adj D C * V.gram)) :=
        (Matrix.map_mul (L := g) (M := adj D C * V.gram)).symm
      have e : isoPart V W C (ratW W S g + x) = isoPart V W C (ratW W S g) + isoPart V W C x := Ah.map_add _ _
      have e2 : symplOH V W (isoPart V W C (ratW W S g)) (isoPart V W C x) = 0 := by
        unfold symplOH
        rw [symplO_isoPart_zero V W C C h0, mul_zero]
      show f (isoPart V W C (ratW W S g + x)) = _
      rw [e, hu, hf.quasi, ← hu, e2, neg_zero, ψ.map_zero_eq_one, one_mul])
    (by simpa only [hterm] using hsum)
  have hA0 : isoPart V W C 0 = 0 := Ah.map_zero
  simp only [hA0] at hF
  have hr : ∀ y, res V V' W C B μ 𝓨 (heisO ψ V W (isoPart V W C' (Matrix.map y (incA D))) f) 0 = T y f := fun y => hres _
  simp only [hr]
  exact ⟨hsum, by simpa only [hterm] using hF⟩
end GlobalTheory.TwFour
