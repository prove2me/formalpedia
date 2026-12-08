-- Prove2me | solution 1 for GlobalTheory.T.reconfigured_triple_local_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:32:21.347545+00:00
-- url     : https://prove2.me/submissions/c825913a-6f5e-47eb-a171-856ce77eedbe

import Mathlib
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCocompactInArithmetic
import Definitions.hex_85.hex_06.Def_Development_AutomorphicArithmetic_LocalEmbeddings_MidUnfold
import Definitions.hex_cf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTripleLocalIdentity
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_ce.hex_77.Thm_GlobalTheory_AdeleCocompactExt_exists_compact_adeleE
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_7c.hex_39.Thm_GlobalTheory_AdelicUnitaryTop_nonempty_homeomorph
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_88.hex_37.Thm_GlobalTheory_CoverDS_HasTypes_of_equiv
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_77.hex_b3.Thm_GlobalTheory_CtLeviCont_cocompact_unip
import Theorems.hex_43.hex_6b.Thm_GlobalTheory_CtTyp_coe_twAbs
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_4f.hex_e1.Thm_GlobalTheory_HaarFundDom_exists_haar_fundDom_mass_one
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_LocGL_IsGenericFor_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_4e.hex_55.Thm_GlobalTheory_Member_Arch_mat_ext
import Theorems.hex_88.hex_65.Thm_GlobalTheory_MidUnfold_conj_fix
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_MidUnfold_conj_leviW
import Theorems.hex_57.hex_35.Thm_GlobalTheory_MidUnfold_continuous_leviW
import Theorems.hex_51.hex_74.Thm_GlobalTheory_MidUnfold_continuous_shearHom
import Theorems.hex_f8.hex_1f.Thm_GlobalTheory_MidUnfold_isClosed_capN
import Theorems.hex_19.hex_cf.Thm_GlobalTheory_MidUnfold_isClosed_stabY
import Theorems.hex_60.hex_07.Thm_GlobalTheory_MidUnfold_leviW_conj
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_MidUnfold_leviW_inj
import Theorems.hex_10.hex_83.Thm_GlobalTheory_MidUnfold_leviW_rat_iff
import Theorems.hex_32.hex_c8.Thm_GlobalTheory_MidUnfold_mem_capN
import Theorems.hex_ed.hex_cb.Thm_GlobalTheory_MidUnfold_shearHom_apply
import Theorems.hex_98.hex_96.Thm_GlobalTheory_MidUnfold_shear_conj
import Theorems.hex_8c.hex_ee.Thm_GlobalTheory_MidUnfold_shear_inj
import Theorems.hex_57.hex_f3.Thm_GlobalTheory_MidUnfold_shear_rat_iff
import Theorems.hex_d1.hex_e4.Thm_GlobalTheory_MidUnfold_spans_of_span
import Theorems.hex_1f.hex_80.Thm_GlobalTheory_MidUnfold_stabY_eq_sup
import Theorems.hex_54.hex_59.Thm_GlobalTheory_MidUnfold_unip_eq_sup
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
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_84.hex_de.Thm_GlobalTheory_RatUDiscrete_discreteTopology_ratU
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_e7.hex_bf.Thm_GlobalTheory_SemiMean_exists_mass_one
import Theorems.hex_b8.hex_7c.Thm_GlobalTheory_SemiMean_isClosed_of_cocompact
import Theorems.hex_f9.hex_8a.Thm_GlobalTheory_SemiUnfold_cocompact_of_semi
import Theorems.hex_66.hex_5d.Thm_GlobalTheory_SemiUnfold_countable_subgroupOf
import Theorems.hex_e7.hex_35.Thm_GlobalTheory_SemiUnfold_mean_factor
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_SemiUnfold_unfold_semi
import Theorems.hex_1f.hex_ad.Thm_GlobalTheory_SkewDet_det_ne_zero_of_isSkew
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_38.hex_fc.Thm_GlobalTheory_StdPar_isClosed_unip
import Theorems.hex_64.hex_a9.Thm_GlobalTheory_SwapShearLines_span_plane
import Theorems.hex_e6.hex_c5.Thm_GlobalTheory_SwapShearLines_swap_shear_lines
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_05.hex_83.Thm_GlobalTheory_ThK_FlagSemi_IsFrame_ext
import Theorems.hex_03.hex_9a.Thm_GlobalTheory_ThK_FlagSemi_IsFrame_isLevi
import Theorems.hex_3a.hex_86.Thm_GlobalTheory_ThK_FlagSemi_exists_isFrame
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_27.hex_6b.Thm_GlobalTheory_UnipCT_countable_ratU
import Theorems.hex_12.hex_99.Thm_GlobalTheory_UnipCT_isClosed_unip
import Theorems.hex_30.hex_16.Thm_GlobalTheory_UnipCT_topFacts
import Theorems.hex_75.hex_49.Thm_GlobalTheory_UnipCocompact_cocompact_unip
import Theorems.hex_28.hex_7a.Thm_GlobalTheory_UnitarySplit_mat_ext
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_7d.hex_97.Thm_GlobalTheory_UnitaryVol_countable_ratU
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
import Theorems.hex_ca.hex_e1.Thm_P2M_GlobalTheory_SwapShearLines_inclR_injective__fb27ccc2ac36
import Theorems.hex_0d.hex_22.Thm_P2M_GlobalTheory_SwapShearLines_sig_invol__491fd462b11d
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3f.hex_71.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFrame
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.CtTyp.coe_twAbs
attribute [local simp] GlobalTheory.CuspBlock.glCast_rfl
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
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
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resL_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resR_lagr
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KFinVec.mem_kFinSub
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
private theorem unfold_add {G A ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [l1 : LocallyCompactSpace A]
    [l2 : SecondCountableTopology A] [l3 : T2Space A] [m : MeasurableSpace A] [l4 : BorelSpace A] [Countable ι]
    (j : ι → A) (hj : Function.Injective j) (Λ : AddSubgroup A) (hΛ : ∀ a, a ∈ Λ ↔ ∃ c, j c = a)
    (hK : ∃ K : Set A, IsCompact K ∧ ∀ a : A, ∃ c, a - j c ∈ K)
    (Γ N : Subgroup G) [DiscreteTopology Γ] [Countable Γ] (hN : IsClosed (N : Set G)) (s : Multiplicative A →* G)
    (hs : Continuous s) (hc : ∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N)
    (hinj : ∀ n ∈ N, ∀ n' ∈ N, ∀ h h', n * s h = n' * s h' → n = n' ∧ h = h')
    (hrat : ∀ n ∈ N, ∀ h, n * s h ∈ Γ ↔ n ∈ Γ ∧ h ∈ AddSubgroup.toSubgroup Λ)
    (P : Subgroup G) (hPe : P = N ⊔ s.range) (hP : ∃ C : Set P, IsCompact C ∧ ∀ n : P, ∃ γ ∈ Γ.subgroupOf P, γ * n ∈ C) :
    (∃ C : Set N, IsCompact C ∧ ∀ n : N, ∃ γ ∈ Γ.subgroupOf N, γ * n ∈ C) ∧
    ∃ μ : Measure A, μ.IsAddHaarMeasure ∧
      ∀ (ν : Measure N) (𝓓 : Set N), ν.IsHaarMeasure → IsFundamentalDomain (Γ.subgroupOf N) 𝓓 ν → ν 𝓓 = 1 →
      ∀ (μ' : Measure P) (𝓕' : Set P), μ'.IsHaarMeasure → IsFundamentalDomain (Γ.subgroupOf P) 𝓕' μ' → μ' 𝓕' = 1 →
      ∀ φ : G → ℂ, Measurable φ → (∀ γ ∈ Γ, γ ∈ N → ∀ x, φ (γ * x) = φ x) → ∀ C : ℝ,
      (∀ x ∈ P, Summable (fun c => ‖φ (s (.ofAdd (j c)) * x)‖) ∧ ∑' c, ‖φ (s (.ofAdd (j c)) * x)‖ ≤ C) →
      Integrable (fun a => ∫ n in 𝓓, φ (n.1 * s (.ofAdd a)) ∂ν) μ ∧
        ∫ r in 𝓕', ∑' c, φ (s (.ofAdd (j c)) * r.1) ∂μ' = ∫ a, ∫ n in 𝓓, φ (n.1 * s (.ofAdd a)) ∂ν ∂μ := by
  haveI : LocallyCompactSpace (Multiplicative A) := l1
  haveI : SecondCountableTopology (Multiplicative A) := l2
  haveI : T2Space (Multiplicative A) := l3
  letI : MeasurableSpace (Multiplicative A) := m
  haveI : BorelSpace (Multiplicative A) := ⟨l4.measurable_eq⟩
  let eK : ι ≃ AddSubgroup.toSubgroup Λ := Equiv.ofBijective (fun c => ⟨.ofAdd (j c), (hΛ _).2 ⟨c, rfl⟩⟩)
    ⟨fun c c' h => hj (congrArg Subtype.val h), fun k => by
      obtain ⟨c, hc⟩ := (hΛ _).1 k.2
      exact ⟨c, Subtype.ext hc⟩⟩
  haveI : Countable (AddSubgroup.toSubgroup Λ) := Countable.of_equiv _ eK
  have hr : ∀ k : AddSubgroup.toSubgroup Λ, s k ∈ Γ := fun k => by simpa using (hrat 1 (one_mem _) k).2 ⟨one_mem _, k.2⟩
  haveI : DiscreteTopology (AddSubgroup.toSubgroup Λ) := DiscreteTopology.of_continuous_injective
    (f := fun k : AddSubgroup.toSubgroup Λ => (⟨s k, hr k⟩ : Γ))
    (Continuous.subtype_mk (hs.comp continuous_subtype_val) hr) fun k k' h =>
      Subtype.ext (hinj 1 (one_mem _) 1 (one_mem _) _ _ (congrArg (1 * ·) (congrArg Subtype.val h))).2
  obtain ⟨K₀, hK₀, hK₀s⟩ := hK
  obtain ⟨μ, 𝓔, hμ, h𝓔, h𝓔1⟩ := GlobalTheory.HaarFundDom.exists_haar_fundDom_mass_one (Multiplicative A)
    (AddSubgroup.toSubgroup Λ) K₀ hK₀ fun g => by
      obtain ⟨c, hc⟩ := hK₀s g.toAdd
      refine ⟨(eK c)⁻¹, ?_⟩
      rw [sub_eq_neg_add] at hc
      exact hc
  refine ⟨GlobalTheory.SemiUnfold.cocompact_of_semi Γ N hN s hs hc hinj _ hrat (hPe ▸ hP), μ,
    { lt_top_of_isCompact := fun K hK => hμ.lt_top_of_isCompact hK
      map_add_left_eq_self := fun g => hμ.map_mul_left_eq_self (Multiplicative.ofAdd g)
      open_pos := hμ.open_pos }, fun ν 𝓓 hν h𝓓 k1 μ' 𝓕' hμ' h𝓕' h1' φ hφ hφi C hC => ?_⟩
  obtain ⟨hI, hE⟩ := GlobalTheory.SemiUnfold.unfold_semi Γ N hN s hs hc hinj _ hrat P hPe
    (GlobalTheory.SemiMean.isClosed_of_cocompact Γ P hP) μ 𝓔 h𝓔 h𝓔1 ν 𝓓 h𝓓 k1 μ' 𝓕' hμ' h𝓕' h1' φ hφ hφi C fun x hx => by
      rw [← eK.summable_iff, ← eK.tsum_eq]
      exact hC x hx
  refine ⟨hI, Eq.trans ?_ hE⟩
  simp only [← eK.tsum_eq]
  rfl
end

set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
set_option maxHeartbeats 400000
open GlobalTheory.MidUnfold GlobalTheory.SemiUnfold GlobalTheory.ThK.FlagSemi
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (V : Spc F E a) (V' : Spc F E b) (W₁' : Spc F E (a + b)), IsTriple B (reG G₁ V V' W₁') X om₁ om₁' →
    ∀ (e : ℕ) (W₂ : Spc F E e) (H₂ : Plane E (a + b) e) (i₀ i₁ : ℕ), H₂.IsAdapted σ B (reG G₁ V V' W₁').W W₂ i₀ i₁ →
    ∀ emb : UA σ G₁.W.J → UA σ G.W.J, (∀ h₁, IsLevi H' 1 h₁ (emb h₁)) →
    ∀ w : UA σ G.W.J, IsSwap H' H₂ w → ∀ nn : AE F E → UA σ G.W.J, IsShear H' H₂ nn →
    ∀ f : UA σ G.W.J → ℂ, Measurable f → (∀ p ∈ ratU σ G.W.J, GlobalTheory.ConeSmallSer.StabLn H'.x p → ∀ h, f (p * h) = f h) →
    (∀ u ∈ unip σ G.W H', ∀ h, f (u * h) = f h) →
    (∀ g, ∃ C : ℝ, ∀ u ∈ unip σ G.W H', Summable (fun c : E => ‖f (w * nn (inclR (F := F) (AF F) c) * u * g)‖) ∧
      ∑' c : E, ‖f (w * nn (inclR (F := F) (AF F) c) * u * g)‖ ≤ C) →
    ∀ Gf : UA σ G.W.J → ℂ, (∀ g, IsCT H₂ (fun h₁ => f (emb h₁ * g)) (fun h₁ => Gf (emb h₁ * g))) →
    ∃ (κ : ℂ) (ν : @Measure (AE F E) (borel _)), κ ≠ 0 ∧ @Measure.IsAddHaarMeasure _ _ _ (borel _) ν ∧
      ∀ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure →
        IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ g : UA σ G.W.J,
          Integrable (fun c => Gf (w * nn c * g)) ν ∧
          ∫ u in 𝓕, ∑' c : E, f (w * nn (inclR (F := F) (AF F) c) * u.1 * g) ∂μ = κ * ∫ c, Gf (w * nn c * g) ∂ν := by
  intro F E _ _ _ _ _ σ B a b G G₁ H H' hC X om om' om₁ om₁' hT hT₁ V V' W₁' hT₁' e W₂ H₂ i₀ i₁ hH₂ emb hemb w hw nn hn
    f hfm hfS hfN hfB Gf hGf
  have hH' := hC.hH'
  have hσ : ∀ t, σ (σ t) = t := GlobalTheory.SwapShearLines.sig_invol' hT.base.cm
  obtain ⟨π, hF⟩ := exists_isFrame H' hσ hT.geo.hW.skew hH'.rank hH'.xx hH'.yy hH'.xy hH'.orth hH'.gram
    (GlobalTheory.SkewDet.det_ne_zero_of_isSkew F E σ B _ _ _ G₁.W hT₁.geo.hW)
  have hS : Spans F H₂ := spans_of_span H₂ (GlobalTheory.SwapShearLines.span_plane B H₂ _ W₂ _ _ hH₂ hT₁'.geo.hW.lat)
  have hlev : ∀ h, emb h = hF.1.levi h := fun h => by
    obtain ⟨h1, h2, h3⟩ := hemb h
    obtain ⟨k1, k2, k3⟩ := hF.isLevi h
    exact mat_ext (hF.ext (h1.trans k1.symm) (h2.trans k2.symm) (h3.trans k3.symm))
  have hr : ∀ c : E, nn (inclR (F := F) (AF F) c) ∈ ratU σ G.W.J := fun c =>
    (mul_mem_cancel_left hw.1).1 ((GlobalTheory.SwapShearLines.swap_shear_lines F E σ B a b G G₁ H H' hC X om om' om₁ om₁' hT hT₁
      V V' W₁' hT₁' e W₂ H₂ i₀ i₁ hH₂ emb hemb w hw nn hn).2.1 c)

  obtain ⟨i1, i2, i3, i4⟩ := GlobalTheory.UnipCT.topFacts σ G.W.J
  obtain ⟨j1, j2, j3, j4⟩ := GlobalTheory.UnipCT.topFacts σ G₁.W.J
  haveI : BorelSpace (UA σ G.W.J) := ⟨rfl⟩
  haveI : BorelSpace (UA σ G₁.W.J) := ⟨rfl⟩
  haveI : LocallyCompactSpace (unip σ G₁.W H₂) := (GlobalTheory.UnipCT.isClosed_unip σ _ _).locallyCompactSpace
  haveI : SecondCountableTopology (unip σ G₁.W H₂) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI := GlobalTheory.RatUDiscrete.discreteTopology_ratU F E σ _ G.W.J
  haveI := GlobalTheory.RatUDiscrete.discreteTopology_ratU F E σ _ G₁.W.J
  haveI := GlobalTheory.UnipCT.countable_ratU (σ := σ) G.W.J
  haveI := GlobalTheory.UnipCT.countable_ratU (σ := σ) G₁.W.J
  haveI := countable_subgroupOf (ratU σ G₁.W.J) (unip σ G₁.W H₂)
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  haveI := GlobalTheory.AdelicUnitaryTop.secondCountable_adele F
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  obtain ⟨e0⟩ := GlobalTheory.AdelicUnitaryTop.nonempty_homeomorph (F := F) (E := E) (AF F)
  haveI l1 : LocallyCompactSpace (AE F E) := e0.isClosedEmbedding.locallyCompactSpace
  haveI l2 : SecondCountableTopology (AE F E) := e0.secondCountableTopology
  haveI l3 : T2Space (AE F E) := e0.isEmbedding.t2Space
  letI : MeasurableSpace (AE F E) := borel _
  haveI : BorelSpace (AE F E) := ⟨rfl⟩
  haveI : Countable E := Countable.of_equiv _ (Module.finBasis ℚ E).equivFun.toEquiv.symm
  have c1 : GlobalTheory.Cusp.Cocompact (ratU σ G.W.J) (unip σ G.W H') :=
    GlobalTheory.UnipCocompact.cocompact_unip F E σ B _ _ G X om om' hT _ G₁.W H' _ _ hH'
  have c2 : GlobalTheory.Cusp.Cocompact (ratU σ G₁.W.J) (unip σ G₁.W H₂) :=
    GlobalTheory.UnipCocompact.cocompact_unip F E σ B _ _ (reG G₁ V V' W₁') X om₁ om₁' hT₁' _ W₂ H₂ _ _ hH₂
  obtain ⟨c3, ν, hν, hU⟩ := unfold_add (fun c : E => inclR (F := F) (AF F) c) GlobalTheory.SwapShearLines.inclR_injective'
    (inclR (F := F) (E := E) (AF F)).toAddMonoidHom.range (fun _ => Iff.rfl)
    (GlobalTheory.AdeleCocompactExt.exists_compact_adeleE F E) (ratU σ G.W.J) (stabY σ G.W H' H₂) (isClosed_stabY _ _ _)
    (shearHom hF hS hn) (continuous_shearHom hF hS hn) (shear_conj hF hS hn)
    (shear_inj hF hS hn hH'.xy (hH'.orth H₂.x).2) (shear_rat_iff hF hS hn hH'.xy (hH'.orth H₂.x).2 hr)
    _ (unip_eq_sup hF hS hn) c1
  refine ⟨1, ν, one_ne_zero, hν, fun μ 𝓕 hμ h𝓕 h1 g => ?_⟩

  obtain ⟨μy, 𝓓, hμy, h𝓓, h𝓓1⟩ := GlobalTheory.SemiMean.exists_mass_one _ _ c3
  obtain ⟨μ₂, 𝓕₂, hμ₂, h𝓕₂, h𝓕₂1⟩ := GlobalTheory.SemiMean.exists_mass_one _ _ c2
  have hinv : ∀ y, ∀ γ ∈ ratU σ G.W.J, γ ∈ stabY σ G.W H' H₂ → ∀ x, f (w * (γ * x) * y) = f (w * x * y) := by
    intro y γ hγ hγ' x
    rw [← hfS (w * γ * w⁻¹) (mul_mem (mul_mem hw.1 hγ) (inv_mem hw.1))
      ⟨1, by rw [Units.val_one, one_smul]; exact conj_fix hw hγ'⟩ (w * x * y)]
    congr 1; group
  have hfib : ∀ y, ∫ v in 𝓓, f (w * v.1 * y) ∂μy = Gf (w * y) := fun y => by
    have h2 : Gf (emb 1 * (w * y)) = ∫ u in 𝓕₂, f (emb (u.1 * 1) * (w * y)) ∂μ₂ := hGf (w * y) μ₂ 𝓕₂ hμ₂ h𝓕₂ h𝓕₂1 1
    have h3 : ∀ n ∈ capN σ G.W H' w, ∀ h : unip σ G₁.W H₂,
        f (w * (n * leviW H₂ hF w h) * y) = f (emb (h.1 * 1) * (w * y)) := fun n hn' h => by
      rw [mul_one, hlev, ← hfN _ (mem_capN.1 hn').2 (hF.1.levi h.1 * (w * y)), ← mul_assoc (w * n * w⁻¹), ← conj_leviW,
        ← mul_assoc _ w y, inv_mul_cancel_right]
    rw [hlev 1, map_one, one_mul] at h2
    rw [h2]
    exact mean_factor (ratU σ G.W.J) (capN σ G.W H' w) isClosed_capN (leviW H₂ hF w) (continuous_leviW hF)
      (leviW_conj hF hS hw) (leviW_inj hF) _ (leviW_rat_iff hF hw) _ (stabY_eq_sup hF hS hw) c3 μ₂ 𝓕₂ h𝓕₂ h𝓕₂1
      μy 𝓓 hμy h𝓓 h𝓓1 (fun x => f (w * x * y)) (fun h => f (emb (h.1 * 1) * (w * y))) h3 (hinv y)
  obtain ⟨C, hCb⟩ := hfB g
  have hm : Measurable fun x => f (w * x * g) := hfm.comp (Continuous.measurable (by fun_prop))
  obtain ⟨hI, hE⟩ := hU μy 𝓓 hμy h𝓓 h𝓓1 μ 𝓕 hμ h𝓕 h1 (fun x => f (w * x * g)) hm (hinv g) C fun x hx => by
    simpa only [shearHom_apply, toAdd_ofAdd, mul_assoc] using hCb x hx
  have h4 : ∀ c, ∫ n in 𝓓, f (w * (n.1 * nn c) * g) ∂μy = Gf (w * nn c * g) := fun c => by
    rw [mul_assoc w (nn _), ← hfib]
    simp only [mul_assoc]
  simp only [shearHom_apply, toAdd_ofAdd, h4] at hI hE
  refine ⟨hI, ?_⟩
  rw [one_mul, ← hE]
  simp only [mul_assoc]
end _root_.GlobalTheory.T
