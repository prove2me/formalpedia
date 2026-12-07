-- Prove2me | solution 1 for GlobalTheory.T.induced_character_composition_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:16.019182+00:00
-- url     : https://prove2.me/submissions/8fae6384-d0b1-4139-ac5a-78b5ad4f080d

import Mathlib
import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_2d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorDeterminantPairEquivStatement
import Definitions.hex_74.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquivStatement
import Definitions.hex_7e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompositionSeriesIntertwiningChainStatement
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharacterCompositionSeries
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_c5.hex_87.Thm_GlobalTheory_EmptyFirstBlock_trueEquiv_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_0a.hex_89.Thm_GlobalTheory_IndLineGL_CellTorus_cellFunctor_torusPt
import Theorems.hex_5d.hex_b9.Thm_GlobalTheory_IndLineGL_CellTorus_modExp_three_two
import Theorems.hex_61.hex_81.Thm_GlobalTheory_IndLineGL_CellTorus_modExp_three_zero
import Theorems.hex_80.hex_0f.Thm_GlobalTheory_IndLineGL_CellTorus_torusPt_central
import Theorems.hex_5c.hex_1f.Thm_GlobalTheory_IndLineGL_glCast_rfl
import Theorems.hex_db.hex_55.Thm_GlobalTheory_IndLineGL_isSmooth_detPair
import Theorems.hex_95.hex_53.Thm_GlobalTheory_IndLineGL_smul_of_equiv
import Theorems.hex_a5.hex_35.Thm_GlobalTheory_IndLineGL_torusPt_one
import Theorems.hex_d4.hex_6e.Thm_GlobalTheory_IndLineGL_torusPt_two
import Theorems.hex_5a.hex_77.Thm_GlobalTheory_IndLineGL_torusPt_zero
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_dd.hex_c0.Thm_GlobalTheory_IntegerScalarIntegral_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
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
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_cols
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_SmGL_absPow_add
import Theorems.hex_4d.hex_4f.Thm_GlobalTheory_SmGL_absPow_neg
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_c3.hex_fd.Thm_GlobalTheory_T_cell_functor_determinant_pair_equiv
import Theorems.hex_f8.hex_a6.Thm_GlobalTheory_T_composition_series_intertwining_chain
import Theorems.hex_83.hex_6c.Thm_GlobalTheory_T_parabolic_induction_column_equiv
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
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
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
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
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
import Theorems.hex_c9.hex_1f.Thm_P2M_Formalism_L2_NC_HC_one___541991261b81
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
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
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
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
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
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
attribute [local simp] Formalism.IndefR.NX.coe_sqrtO
attribute [local simp] Formalism.IndefR.NX.mulC_ofAdd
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
attribute [local simp] GlobalTheory.EmptyFirstBlock.trueEquiv_apply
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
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
attribute [local simp] P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
attribute [local simp] P2M_Formalism_L2_NC_HC_mul___082d14869b16
attribute [local simp] P2M_Formalism_L2_NC_HC_one___541991261b81
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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


section
open scoped TensorProduct
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
namespace GlobalTheory.IndLineGL.TorusPiece
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem delta_torus (m : ℕ) (t₁ t₂ : kˣ) :
    deltaHalf k (fun i : Fin 3 => Fin (blk3 m i)) (torusPt k m t₁ t₂) =
      absPow k (((m : ℂ) + 1) / 2) t₁ * absPow k (-((m : ℂ) + 1) / 2) t₂ := by
  rw [deltaHalf_apply, Fin.prod_univ_three, torusPt_zero, torusPt_one, torusPt_two,
    Matrix.GeneralLinearGroup.det_scalar, Matrix.GeneralLinearGroup.det_scalar, map_one, map_one, mul_one,
    CellTorus.modExp_three_zero, CellTorus.modExp_three_two, Fintype.card_fin, Fintype.card_fin]
  have h0 : blk3 m 0 = 1 := rfl
  have h1 : blk3 m 1 = m := rfl
  have h2 : blk3 m 2 = 1 := rfl
  rw [h0, h1, h2, pow_one, pow_one]
  congr 3 <;> push_cast <;> ring
private theorem delta_mid (m : ℕ) (h : GL (Fin m) k) :
    deltaHalf k (fun i : Fin 3 => Fin (blk3 m i)) (midIncl k m h) = 1 := by
  have h0 : (midIncl k m h) 0 = 1 := by
    show Pi.mulSingle (M := fun i : Fin 3 => GL (Fin (blk3 m i)) k) 1 h 0 = 1
    exact Pi.mulSingle_eq_of_ne (by decide) _
  have h2 : (midIncl k m h) 2 = 1 := by
    show Pi.mulSingle (M := fun i : Fin 3 => GL (Fin (blk3 m i)) k) 1 h 2 = 1
    exact Pi.mulSingle_eq_of_ne (by decide) _
  rw [deltaHalf_apply, Fin.prod_univ_three, h0, h2]
  have hm : modExp (fun i : Fin 3 => Fin (blk3 m i)) 1 = 0 := by
    simp [modExp, Finset.sum_filter, Fin.sum_univ_three]
  rw [hm, map_one, map_one, map_one, map_one, mul_one]
  simp
private theorem delta_cell (x x' : ℕ) (χ₁ χ₂ : kˣ →* ℂˣ) (t₁ t₂ : kˣ) :
    (χ₁ * absPow k ((x' : ℂ) / 2)) t₁ * (χ₁ * absPow k (-(x' : ℂ) / 2)) t₂ =
      deltaHalf k (fun i : Fin 3 => Fin (blk3 (x + x') i)) (torusPt k (x + x') t₁ t₂) *
        cellChar k (x + 2) x' χ₁ χ₂ (b₀ x x').1 t₁ t₂ := by
  rw [delta_torus, cellChar, Fintype.prod_bool]
  have e1 : (x' : ℂ) / 2 = (((x + x' : ℕ) : ℂ) + 1) / 2 + (1 - ((x + 2 : ℕ) : ℂ)) / 2 := by push_cast; ring
  have e2 : -(x' : ℂ) / 2 = -(((x + x' : ℕ) : ℂ) + 1) / 2 + (((x + 2 : ℕ) : ℂ) - 1) / 2 := by push_cast; ring
  rw [e2, e1, absPow_add, absPow_add]
  have a1 : (b₀ x x').1 true 0 = 0 := rfl
  have a2 : (b₀ x x').1 true 2 = 0 := rfl
  have a3 : (b₀ x x').1 false 0 = 1 := rfl
  have a4 : (b₀ x x').1 false 2 = 1 := rfl
  rw [a1, a2, a3, a4]
  simp only [cond_true, cond_false, pow_zero, pow_one, MonoidHom.mul_apply, one_mul]
  have key : ∀ a b c d e f : ℂˣ, a * (b * c) * (d * (e * f)) = b * e * (a * c * (d * f)) := by
    intros; ac_rfl
  exact key _ _ _ _ _ _
private theorem exists_ne {χ₁ χ₂ : kˣ →* ℂˣ} (h : ∀ t : ℝ, χ₁ * χ₂⁻¹ ≠ absPow k (t : ℂ)) (r s : ℝ) :
    ∃ a, (χ₁ * absPow k (r : ℂ)) a ≠ (χ₂ * absPow k (s : ℂ)) a := by
  by_contra hc
  push Not at hc
  have e : χ₁ * absPow k (r : ℂ) = χ₂ * absPow k (s : ℂ) := MonoidHom.ext hc
  apply h (s - r)
  rw [Complex.ofReal_sub, sub_eq_add_neg, absPow_add, absPow_neg, mul_inv_eq_iff_eq_mul, mul_right_comm,
    eq_mul_inv_iff_mul_eq, e, mul_comm]
private theorem exists_sep (x x' : ℕ) {χ₁ χ₂ : kˣ →* ℂˣ} (h : ∀ t : ℝ, χ₁ * χ₂⁻¹ ≠ absPow k (t : ℂ))
    (b : SizeMatrix (Two (Fin (x + 2)) (Fin x')) fun j : Fin 3 => Fin (blk3 (x + x') j)) (hb : b ≠ b₀ x x') :
    ∃ p : kˣ × kˣ, cellChar k (x + 2) x' χ₁ χ₂ (b₀ x x').1 p.1 p.2 ≠ cellChar k (x + 2) x' χ₁ χ₂ b.1 p.1 p.2 := by
  have hc0 : b.1 true 0 + b.1 false 0 = 1 := by
    have := b.2.2 0
    rw [Fintype.sum_bool, Fintype.card_fin] at this
    exact this
  have hc2 : b.1 true 2 + b.1 false 2 = 1 := by
    have := b.2.2 2
    rw [Fintype.sum_bool, Fintype.card_fin] at this
    exact this
  have hrf : b.1 false 0 + b.1 false 1 + b.1 false 2 = x + 2 := by
    have := b.2.1 false
    rw [Fin.sum_univ_three] at this
    rw [this]; exact Fintype.card_fin _
  have hrt : b.1 true 0 + b.1 true 1 + b.1 true 2 = x' := by
    have := b.2.1 true
    rw [Fin.sum_univ_three] at this
    rw [this]; exact Fintype.card_fin _
  have a1 : (b₀ x x').1 true 0 = 0 := rfl
  have a2 : (b₀ x x').1 true 2 = 0 := rfl
  have a3 : (b₀ x x').1 false 0 = 1 := rfl
  have a4 : (b₀ x x').1 false 2 = 1 := rfl
  by_cases h0 : b.1 true 0 = 1
  · obtain ⟨a, ha⟩ := exists_ne h ((1 - ((x + 2 : ℕ) : ℝ)) / 2) ((1 - (x' : ℝ)) / 2)
    refine ⟨(a, 1), ?_⟩
    have h0' : b.1 false 0 = 0 := by omega
    simp only [cellChar, Fintype.prod_bool, a1, a2, a3, a4, h0, h0', cond_true, cond_false, map_one, one_pow,
      pow_zero, pow_one, mul_one, one_mul]
    push_cast at ha ⊢
    exact ha
  by_cases h2 : b.1 true 2 = 1
  · obtain ⟨a, ha⟩ := exists_ne h ((((x + 2 : ℕ) : ℝ) - 1) / 2) (((x' : ℝ) - 1) / 2)
    refine ⟨(1, a), ?_⟩
    have h0' : b.1 false 2 = 0 := by omega
    simp only [cellChar, Fintype.prod_bool, a1, a2, a3, a4, h2, h0', cond_true, cond_false, map_one, one_pow,
      pow_zero, pow_one, mul_one, one_mul]
    push_cast at ha ⊢
    exact ha
  exfalso
  apply hb
  apply Subtype.ext
  funext i j
  cases i <;> fin_cases j
  · show b.1 false 0 = 1
    omega
  · show b.1 false 1 = x
    omega
  · show b.1 false 2 = 1
    omega
  · show b.1 true 0 = 0
    omega
  · show b.1 true 1 = x'
    omega
  · show b.1 true 2 = 0
    omega
private theorem prod_rescale {ι J : Type} [AddCommGroup J] [Module ℂ J] (U V : ι → Module.End ℂ J) (d : ι → ℂ)
    (h : ∀ t, U t = d t • V t) (l : List ι) : (l.map U).prod = (l.map d).prod • (l.map V).prod := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.prod_cons, ih, h t, smul_mul_smul_comm]
private theorem cellMid_equiv (χ₁ χ₂ : kˣ →* ℂˣ) (b : Bool → Fin 3 → ℕ) (h1 : b false 0 = b false 2)
    (h2 : b true 0 = b true 2) :
    Nonempty ((cellMid k χ₁ χ₂ b).Equiv
      (prod₂ (detRep (Fin (b false 1)) χ₁) (detRep (Fin (b true 1)) χ₂))) := by
  have key : ∀ α β : kˣ →* ℂˣ, α = χ₁ → β = χ₂ →
      Nonempty ((prod₂ (detRep (Fin (b false 1)) α) (detRep (Fin (b true 1)) β)).Equiv
        (prod₂ (detRep (Fin (b false 1)) χ₁) (detRep (Fin (b true 1)) χ₂))) := by
    rintro _ _ rfl rfl
    exact ⟨Representation.Equiv.refl _⟩
  exact key _ _ (by rw [h1, sub_self, zero_div, absPow_zero, mul_one])
    (by rw [h2, sub_self, zero_div, absPow_zero, mul_one])
private theorem equiv_comp {G H V Y : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y]
    [Module ℂ Y] {ρ : Representation ℂ G V} {τ : Representation ℂ G Y} (e : ρ.Equiv τ) (φ : H →* G) :
    Nonempty (Representation.Equiv (ρ.comp φ) (τ.comp φ)) :=
  ⟨.mk e.toLinearEquiv fun x => e.toIntertwiningMap.isIntertwining' (φ x)⟩
private theorem equiv_of_eq {G H V Y : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y]
    [Module ℂ Y] {ρ : Representation ℂ G V} {τ : Representation ℂ H Y} {φ φ' : H →* G} (h : φ = φ')
    (e : Nonempty (Representation.Equiv (ρ.comp φ) τ)) : Nonempty (Representation.Equiv (ρ.comp φ') τ) := by
  subst h; exact e
private theorem mid_equiv' (a a' m : ℕ) {χ₁ χ₂ : kˣ →* ℂˣ} (h1 : IsSmoothChar χ₁) (h2 : IsSmoothChar χ₂)
    (b : SizeMatrix (Two (Fin a) (Fin a')) fun j : Fin 3 => Fin (blk3 m j))
    (f : ∀ i, (Σ j, Fin (b.1 i j)) ≃ Two (Fin a) (Fin a') i)
    (g : ∀ j, (Σ i, Fin (b.1 i j)) ≃ Fin (blk3 m j)) (h3 : b.1 false 0 = b.1 false 2)
    (h4 : b.1 true 0 = b.1 true 2) (x x' : ℕ) (hx : b.1 false 1 = x) (hx' : b.1 true 1 = x') (hm : x + x' = m) :
    Nonempty (Representation.Equiv
      ((cellFunctor f g (detPair k a a' χ₁ χ₂)).comp ((midIncl k m).comp (glCast k hm)))
      (prod₂ (detRep (Fin x) χ₁) (detRep (Fin x') χ₂))) := by
  subst hx hx'
  have e1 := (GlobalTheory.T.cell_functor_determinant_pair_equiv k a a' m χ₁ χ₂ h1 h2 b f g).some
  have e2 := (GlobalTheory.T.parabolic_induction_column_equiv k a a' m χ₁ χ₂ b f g hm).some
  have e : Representation.Equiv ((cellFunctor f g (detPair k a a' χ₁ χ₂)).comp ((midIncl k m).comp (glCast k hm)))
      (cellMid k χ₁ χ₂ b.1) := (equiv_comp e1 (glCast k hm)).some.trans e2
  exact ⟨e.trans (cellMid_equiv χ₁ χ₂ b.1 h3 h4).some⟩
private theorem mid_equiv (x x' : ℕ) {χ₁ χ₂ : kˣ →* ℂˣ} (h1 : IsSmoothChar χ₁) (h2 : IsSmoothChar χ₂)
    (b : SizeMatrix (Two (Fin (x + 2)) (Fin x')) fun j : Fin 3 => Fin (blk3 (x + x') j)) (hb : b = b₀ x x')
    (f : ∀ i, (Σ j, Fin (b.1 i j)) ≃ Two (Fin (x + 2)) (Fin x') i)
    (g : ∀ j, (Σ i, Fin (b.1 i j)) ≃ Fin (blk3 (x + x') j)) :
    Nonempty (Representation.Equiv ((cellFunctor f g (detPair k (x + 2) x' χ₁ χ₂)).comp (midIncl k (x + x')))
      (prod₂ (detRep (Fin x) χ₁) (detRep (Fin x') χ₂))) := by
  have := mid_equiv' (x + 2) x' (x + x') h1 h2 b f g (by rw [hb]; rfl) (by rw [hb]; rfl) x x'
    (by rw [hb]; rfl) (by rw [hb]; rfl) rfl
  have hg : (midIncl k (x + x')).comp (glCast k (rfl : x + x' = x + x')) = midIncl k (x + x') := by
    rw [glCast_rfl k (x + x'), MonoidHom.comp_id]
  exact equiv_of_eq hg this
private theorem abstract_step {L H J P Q ι : Type} [Group L] [Group H] [AddCommGroup J] [Module ℂ J]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (ρ : Representation ℂ L J) (δ : L →* ℂˣ) (φ : H →* L) (hδ : ∀ h, δ (φ h) = 1)
    (σ : Representation ℂ L Q) (π : Representation ℂ H P) (E : Representation.Equiv (σ.comp φ) π)
    (A : σ.IntertwiningMap (twist ρ δ⁻¹)) (l : List ι) (z : ι → L) (c : ι → ℂ)
    (hl : ∀ w, (l.map fun t => twist ρ δ⁻¹ (z t) - c t • (1 : Module.End ℂ J)).prod w ∈
      LinearMap.range A.toLinearMap) :
    ∃ A' : P →ₗ[ℂ] J, (∀ h w, A' (π h w) = ρ (φ h) (A' w)) ∧
      ∀ w, (l.map fun t => ρ (z t) - ((δ (z t) : ℂ) * c t) • (1 : Module.End ℂ J)).prod w ∈ LinearMap.range A' := by
  refine ⟨A.toLinearMap ∘ₗ E.symm.toIntertwiningMap.toLinearMap, fun h w => ?_, fun w => ?_⟩
  · have h1 := Representation.IntertwiningMap.isIntertwining _ _ E.symm.toIntertwiningMap h w
    have h2 := Representation.IntertwiningMap.isIntertwining _ _ A (φ h) (E.symm.toIntertwiningMap w)
    have h3 : twist ρ δ⁻¹ (φ h) (A (E.symm.toIntertwiningMap w)) = ρ (φ h) (A (E.symm.toIntertwiningMap w)) := by
      rw [twist_apply, MonoidHom.inv_apply, hδ]; simp
    show A (E.symm.toIntertwiningMap (π h w)) = ρ (φ h) (A (E.symm.toIntertwiningMap w))
    rw [h1, ← h3, ← h2]
    rfl
  · rw [prod_rescale _ (fun t => twist ρ δ⁻¹ (z t) - c t • (1 : Module.End ℂ J)) (fun t => (δ (z t) : ℂ))]
    · rw [LinearMap.smul_apply]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨y, hy⟩ := hl w
      refine ⟨E y, ?_⟩
      rw [← hy]
      exact congrArg A.toLinearMap (E.toLinearEquiv.symm_apply_apply y)
    · intro t
      ext v
      simp [twist_apply, smul_sub, smul_smul]
private theorem abstract_filt {L H J P T : Type} [Group L] [Group H] [AddCommGroup J] [Module ℂ J]
    [AddCommGroup P] [Module ℂ P] [Inhabited T]
    (ρ : Representation ℂ L J) (δ : L →* ℂˣ) (φ : H →* L) (hδ : ∀ h, δ (φ h) = 1)
    (π : Representation ℂ H P) (N : ℕ) (S : Fin (N + 1) → Subrepresentation (twist ρ δ⁻¹))
    (hmono : Monotone S) (h0 : S 0 = ⊥) (htop : S (Fin.last N) = ⊤) (t₀ : Fin N)
    (z : T → L) (hz : ∀ p y, y * z p = z p * y) (ξ : T → ℂˣ) (c : Fin N → T → ℂˣ)
    (hc : ∀ t p y, subQuot (S t.succ) (S t.castSucc) (z p) y = (c t p : ℂ) • y)
    (hsep : ∀ t, t ≠ t₀ → ∃ p, ξ p ≠ δ (z p) * c t p)
    (E : Nonempty (Representation.Equiv ((subQuot (S t₀.succ) (S t₀.castSucc)).comp φ) π)) :
    ∃ (l : List (T × ℂ)) (A : P →ₗ[ℂ] J), (∀ p ∈ l, (ξ p.1 : ℂ) ≠ p.2) ∧ (∀ h w, A (π h w) = ρ (φ h) (A w)) ∧
      ∀ w, (l.map fun p => ρ (z p.1) - p.2 • (1 : Module.End ℂ J)).prod w ∈ LinearMap.range A := by
  have hp : ∀ t : Fin N, ∃ p, t ≠ t₀ → ξ p ≠ δ (z p) * c t p := by
    intro t
    by_cases ht : t = t₀
    · exact ⟨default, fun h => absurd ht h⟩
    · obtain ⟨p, hp⟩ := hsep t ht
      exact ⟨p, fun _ => hp⟩
  choose p hp using hp
  obtain ⟨l, A, hl, hA⟩ := GlobalTheory.T.composition_series_intertwining_chain _ _ _ N S hmono h0 htop t₀ (fun t => z (p t)) (fun t => (c t (p t) : ℂ))
    (fun t y => hz _ y) (fun t _ y => hc t _ y)
  obtain ⟨E⟩ := E
  obtain ⟨A', hA1, hA2⟩ := abstract_step ρ δ φ hδ _ _ E A l _ _ hA
  refine ⟨l.map fun t => (p t, (δ (z (p t)) : ℂ) * (c t (p t) : ℂ)), A', ?_, hA1, ?_⟩
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    rw [← Units.val_mul]
    exact fun h => hp t (hl t ht) (Units.val_injective h)
  · intro w
    rw [List.map_map]
    exact hA2 w
end GlobalTheory.IndLineGL.TorusPiece
end

set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.GeometricLemmaFiltration → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (x x' : ℕ) (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → (∀ t : ℝ, χ₁ * χ₂⁻¹ ≠ absPow k (t : ℂ)) →
    ∀ e : (Σ i : Fin 3, Fin (blk3 (x + x') i)) ≃ Fin (x + 2 + x'),
    ∃ (l : List ((kˣ × kˣ) × ℂ))
      (A : IndSp (two (stdSum (rfl : x + x' = x + x'))) (detPair k x x' χ₁ χ₂) →ₗ[ℂ]
        Jacquet (prod₂ (detRep (Fin (x + 2)) χ₁) (detRep (Fin x') χ₂)) (unipRad k e)),
      (∀ p ∈ l, (((χ₁ * absPow k ((x' : ℂ) / 2)) p.1.1 * (χ₁ * absPow k (-(x' : ℂ) / 2)) p.1.2 : ℂˣ) : ℂ) ≠ p.2) ∧
      (∀ h w, A (prod₂ (detRep (Fin x) χ₁) (detRep (Fin x') χ₂) h w) =
        jacU e (prod₂ (detRep (Fin (x + 2)) χ₁) (detRep (Fin x') χ₂)) (midIncl k (x + x') h) (A w)) ∧
      ∀ w, (l.map fun p => jacU e (prod₂ (detRep (Fin (x + 2)) χ₁) (detRep (Fin x') χ₂)) (torusPt k (x + x') p.1.1 p.1.2) -
        p.2 • (1 : Module.End ℂ (Jacquet (prod₂ (detRep (Fin (x + 2)) χ₁) (detRep (Fin x') χ₂)) (unipRad k e)))).prod w ∈
          LinearMap.range A := by
  intro hG k _ _ _ _ x x' χ₁ χ₂ h1 h2 hχ e
  refine (hG k Bool (Fin 3) (Fin (x + 2 + x')) (Two (Fin (x + 2)) (Fin x'))
    (fun j : Fin 3 => Fin (blk3 (x + x') j)) (two (stdSum (rfl : x + 2 + x' = x + 2 + x'))) e).elim
    fun N hN => hN.elim fun bb hbb => ?_
  refine (hbb (ℂ ⊗[ℂ] ℂ) (detPair k (x + 2) x' χ₁ χ₂) (isSmooth_detPair _ _ h1 h2)).elim fun S hS => ?_
  have hE : ∀ t : Fin N, Nonempty ((subQuot (S t.succ) (S t.castSucc)).Equiv
      (cellFunctor (bb t).nonempty_rows.some (bb t).nonempty_cols.some (detPair k (x + 2) x' χ₁ χ₂))) :=
    fun t => hS.2.2.2 t _ _
  refine (bb.surjective (TorusPiece.b₀ x x')).elim fun t₀ ht₀ => ?_
  have hsep : ∀ t, t ≠ t₀ → ∃ p : kˣ × kˣ,
      (χ₁ * absPow k ((x' : ℂ) / 2)) p.1 * (χ₁ * absPow k (-(x' : ℂ) / 2)) p.2 ≠
        deltaHalf k (fun i : Fin 3 => Fin (blk3 (x + x') i)) (torusPt k (x + x') p.1 p.2) *
          cellChar k (x + 2) x' χ₁ χ₂ (bb t).1 p.1 p.2 := fun t ht =>
    (TorusPiece.exists_sep x x' hχ (bb t) (fun h => ht (bb.injective (h.trans ht₀.symm)))).imp fun p hp h =>
      hp (mul_left_cancel ((TorusPiece.delta_cell x x' χ₁ χ₂ p.1 p.2).symm.trans h))
  have hc : ∀ (t : Fin N) (p : kˣ × kˣ) y, subQuot (S t.succ) (S t.castSucc) (torusPt k (x + x') p.1 p.2) y =
      (cellChar k (x + 2) x' χ₁ χ₂ (bb t).1 p.1 p.2 : ℂ) • y := fun t p y =>
    smul_of_equiv (hE t).some (CellTorus.cellFunctor_torusPt k (x + 2) x' (x + x') χ₁ χ₂ (bb t)
      (bb t).nonempty_rows.some (bb t).nonempty_cols.some _ _) y
  have E : Nonempty (Representation.Equiv ((subQuot (S t₀.succ) (S t₀.castSucc)).comp (midIncl k (x + x')))
      (prod₂ (detRep (Fin x) χ₁) (detRep (Fin x') χ₂))) :=
    ⟨(TorusPiece.equiv_comp (hE t₀).some (midIncl k (x + x'))).some.trans
      (TorusPiece.mid_equiv x x' h1 h2 (bb t₀) ht₀ (bb t₀).nonempty_rows.some (bb t₀).nonempty_cols.some).some⟩
  have main := TorusPiece.abstract_filt
    (jacU e (parInd (two (stdSum (rfl : x + 2 + x' = x + 2 + x'))) (detPair k (x + 2) x' χ₁ χ₂)))
    (deltaHalf k fun i : Fin 3 => Fin (blk3 (x + x') i)) (midIncl k (x + x')) (TorusPiece.delta_mid (x + x'))
    (prod₂ (detRep (Fin x) χ₁) (detRep (Fin x') χ₂)) N S hS.1 hS.2.1 hS.2.2.1 t₀
    (fun p : kˣ × kˣ => torusPt k (x + x') p.1 p.2) (fun p y => CellTorus.torusPt_central p.1 p.2 y)
    (fun p => (χ₁ * absPow k ((x' : ℂ) / 2)) p.1 * (χ₁ * absPow k (-(x' : ℂ) / 2)) p.2)
    (fun t p => cellChar k (x + 2) x' χ₁ χ₂ (bb t).1 p.1 p.2) hc hsep E
  exact main
end _root_.GlobalTheory.T
