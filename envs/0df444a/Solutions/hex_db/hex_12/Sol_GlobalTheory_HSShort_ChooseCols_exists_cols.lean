-- Prove2me | solution 1 for GlobalTheory.HSShort.ChooseCols.exists_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:19:20.651228+00:00
-- url     : https://prove2.me/submissions/ecd50cb1-7d46-4e51-879f-b1e516ee58b2

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_bb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMultiplicationFlatColumnsEvalStatement
import Definitions.hex_25.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentOfFiltrationSymbolDetNeZeroStatement
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymbolsOfEvaluatedColumnsHermitianMultSystemStatement
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDeepestFiltrationStepEqRationalStatement
import Definitions.hex_73.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockWordOfTypeProdStatement
import Definitions.hex_99.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExchangeIndependentCompletionStatement
import Definitions.hex_86.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisChoiceDetNeZeroStatement
import Definitions.hex_b0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockSymbolMatrixNeZeroStatement
import Definitions.hex_f4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetColumnsNeZeroOfPointValuesIndependentStatement
import Definitions.hex_5e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShortColumnsDetNeZeroHilbertSamuel
import Theorems.hex_21.hex_48.Thm_GlobalTheory_HSShort_ChooseCols_avoid
import Theorems.hex_e0.hex_e8.Thm_GlobalTheory_HSShort_ChooseCols_span_basis
import Theorems.hex_ef.hex_70.Thm_GlobalTheory_HSShort_ChooseCols_pick_indep
import Theorems.hex_11.hex_67.Thm_GlobalTheory_HSShort_ChooseCols_deep_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_43.hex_01.Thm_GlobalTheory_Adelic_projSys_indep
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_00.hex_c2.Thm_GlobalTheory_HSChoice_Check_avoid
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_f8.hex_50.Thm_GlobalTheory_ProjVar_CxExt_lift_of
import Theorems.hex_a9.hex_97.Thm_GlobalTheory_ProjVar_CxExt_map_of
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_97.hex_a7.Thm_GlobalTheory_T_det_columns_ne_zero_of_pointValues_independent
import Theorems.hex_8e.hex_1e.Thm_GlobalTheory_T_exists_block_word_of_type_prod
import Theorems.hex_c8.hex_ae.Thm_GlobalTheory_T_exists_independent_completion
import Theorems.hex_ff.hex_77.Thm_GlobalTheory_T_finrank_deepestFiltrationStep_eq_rational
import Theorems.hex_51.hex_96.Thm_GlobalTheory_T_hermitianMultiplicationFlat_columns_eval
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_T_linearIndependent_of_filtration_symbol_det_ne_zero
import Theorems.hex_ee.hex_41.Thm_GlobalTheory_T_symbols_of_evaluated_columns_hermitianMultSystem
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_33.hex_57.Thm_GlobalTheory_Vanishing_ProdChart_mulEquiv_apply
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_21.hex_50.Thm_P2M_GlobalTheory_T_det_blockSymbolMatrix_ne_zero__b9f9421a750b
import Theorems.hex_50.hex_16.Thm_P2M_GlobalTheory_T_exists_basis_choice_det_ne_zero__3862afeb0723
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermTools.IsExtension.basis_apply
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.ProjVar.CxExt.lift_of
attribute [local simp] GlobalTheory.ProjVar.CxExt.map_of
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Vanishing.ProdChart.mulEquiv_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.ChooseCols
namespace GlobalTheory.HSShort.ChooseCols
theorem _root_.solution : ∀ (F A : Type) [Field F] [NumberField F] [AddCommGroup A] [Module F A] [Module (𝓞 F) A] [IsScalarTower (𝓞 F) F A] (S : Sys F A), S.Hyp → ∀ (E A' : Type) [Field E] [Algebra F E] [AddCommGroup A'] [Module E A'] (s : Fin S.D → Fin S.N → F) (δ : ℕ) (Φ : S.Flat E A' (fun i k => algebraMap F E (s i k)) δ) (d : ℕ) (b : Module.Basis (Fin d) F (S.V S.T)) (c : Fin d → A →ₗ[F] F), S.IsCo b c → ∃ (col : Fin d → S.Col) (m : Fin δ → S.V 0) (ix : (Σ a : Fin (S.T - S.D), MonoDeg (Fin S.D) a) × Fin δ ↪ Fin d), S.Shape δ col m ix ∧ S.ShortCols col ∧ (Finset.univ.filter fun k => (col k).j = S.D).card = S.deepRank s ∧ S.det c col ≠ 0 := by
  intro F A _ _ _ _ _ _ S hS E A' _ _ _ _ s δ Φ d b c hc
  classical
  have hD1 := hS.one_le
  have hDT := hS.le_T
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  haveI : Infinite E := Infinite.of_injective (Nat.cast : ℕ → E) Nat.cast_injective
  obtain ⟨r0, b0, hb0⟩ := hS.short0
  obtain ⟨rD, bD, hbD⟩ := hS.shortD
  obtain ⟨rT, bT, hbT⟩ := hS.shortT
  obtain ⟨σ0, hσ0⟩ := GlobalTheory.T.exists_basis_choice_det_ne_zero' F E A A' Φ.ι (S.V 0) r0 δ b0 Φ.res Φ.onto
  obtain ⟨l, hl⟩ := avoid E S.N δ Φ.y Φ.y_ne
  have hwX : ∀ q : (Σ a : Fin (S.T - S.D), MonoDeg (Fin S.D) a), ∃ β : Fin S.T → Fin (S.D + 1),
      (∀ i : Fin S.D, (Finset.univ.filter fun r => β r = i.castSucc).card = q.2.1 i) ∧
      (q.2.1.degree = S.T → ∀ r, β r ≠ Fin.last S.D) ∧
      ∀ (M : Type) [Monoid M] (f : Fin (S.D + 1) → M), (List.ofFn fun r => f (β r)).prod =
        (List.ofFn fun i : Fin S.D => f i.castSucc ^ q.2.1 i).prod * f (Fin.last S.D) ^ (S.T - q.2.1.degree) :=
    fun q => GlobalTheory.T.exists_block_word_of_type_prod S.D S.T q.2.1 (by have h1 := q.2.2; have h2 := q.1.2; omega)
  choose βX hβX1 hβX2 hβX3 using hwX
  have hwD : ∀ α : MonoDeg (Fin S.D) (S.T - S.D), ∃ β : Fin (S.T - S.D) → Fin (S.D + 1),
      (∀ i : Fin S.D, (Finset.univ.filter fun r => β r = i.castSucc).card = α.1 i) ∧
      (α.1.degree = S.T - S.D → ∀ r, β r ≠ Fin.last S.D) ∧
      ∀ (M : Type) [Monoid M] (f : Fin (S.D + 1) → M), (List.ofFn fun r => f (β r)).prod =
        (List.ofFn fun i : Fin S.D => f i.castSucc ^ α.1 i).prod * f (Fin.last S.D) ^ (S.T - S.D - α.1.degree) :=
    fun α => GlobalTheory.T.exists_block_word_of_type_prod S.D (S.T - S.D) α.1 (le_of_eq α.2)
  choose βD hβD1 hβD2 hβD3 using hwD
  let s' : Fin S.D → Fin S.N → E := fun i k => algebraMap F E (s i k)
  let g : MonoDeg (Fin S.D) (S.T - S.D) × Fin rD → A' := fun p => pw Φ.mul s' p.1.1 (Φ.ι (bD p.2))
  obtain ⟨hfin, hrank, -⟩ := GlobalTheory.T.finrank_deepestFiltrationStep_eq_rational F A S hS E A' s δ Φ
  obtain ⟨n, σD, hn, hindD⟩ := pick_indep E A' _ g (Φ.U (S.T - S.D)) (deep_span F A S E A' s' δ Φ rD bD).symm hfin
  let X := (Σ a : Fin (S.T - S.D), MonoDeg (Fin S.D) a) × Fin δ
  let m : Fin δ → S.V 0 := fun p => b0 (σ0 p)
  let colX : X → S.Col := fun q => ⟨0, S.T, Nat.zero_add _, βX q.1, m q.2⟩
  let colD : Fin n → S.Col := fun k => ⟨S.D, S.T - S.D, by omega, βD (σD k).1, bD (σD k).2⟩
  let d' := Fintype.card X + n
  let e1 : X ⊕ Fin n ≃ Fin d' := (Equiv.sumCongr (Fintype.equivFin X) (Equiv.refl _)).trans finSumFinEquiv
  let col' : Fin d' → S.Col := fun k => Sum.elim colX colD (e1.symm k)
  let ix' : X ↪ Fin d' := ⟨fun q => e1 (Sum.inl q), fun a a' h => Sum.inl_injective (e1.injective h)⟩
  have hcolX : ∀ q, col' (ix' q) = colX q := fun q => by
    show Sum.elim colX colD (e1.symm (e1 (Sum.inl q))) = colX q
    rw [Equiv.symm_apply_apply]; rfl
  have hcolD : ∀ k, col' (e1 (Sum.inr k)) = colD k := fun k => by
    show Sum.elim colX colD (e1.symm (e1 (Sum.inr k))) = colD k
    rw [Equiv.symm_apply_apply]; rfl
  have hrange : ∀ k, k ∉ Set.range ix' → ∃ k', e1 (Sum.inr k') = k := by
    intro k hk
    rcases h : e1.symm k with q | k'
    · exact absurd ⟨q, show e1 (Sum.inl q) = k by rw [← h, Equiv.apply_symm_apply]⟩ hk
    · exact ⟨k', by rw [← h, Equiv.apply_symm_apply]⟩
  have hshape' : S.Shape δ col' m ix' := by
    refine ⟨fun q => by rw [hcolX], fun q => by rw [hcolX], fun q => ?_, fun k hk => ?_⟩
    · rw [hcolX]; exact hβX1 q.1
    · obtain ⟨k', rfl⟩ := hrange k hk
      left
      rw [hcolD]
      exact ⟨rfl, hβD2 _ (σD k').1.2⟩
  let v : Fin d' → A' := fun k => word Φ.mul (fun q j => join s' l ((col' k).β q, j)) (Φ.ι (col' k).x)
  obtain ⟨hsym, hdeepU⟩ := GlobalTheory.T.symbols_of_evaluated_columns_hermitianMultSystem F A S hS E A' s' δ Φ d' col' m ix' hshape' l
  have hj : ∀ (i : Fin S.D) (j : Fin S.N), join s' l (Fin.castSucc i, j) = s' i j := fun i j => by simp [join]
  have hvD : ∀ k', v (e1 (Sum.inr k')) = g (σD k') := by
    intro k'
    show word Φ.mul (fun q j => join s' l ((col' (e1 (Sum.inr k'))).β q, j)) (Φ.ι (col' (e1 (Sum.inr k'))).x) = _
    rw [hcolD]
    show word Φ.mul (fun q j => join s' l (βD (σD k').1 q, j)) (Φ.ι (bD (σD k').2 : A)) =
      pw Φ.mul s' (σD k').1.1 (Φ.ι (bD (σD k').2 : A))
    have h3 := hβD3 (σD k').1 (Module.End E A') (fun x => Φ.mul (fun j => join s' l (x, j)))
    unfold word pw
    rw [h3, (σD k').1.2, Nat.sub_self, pow_zero, mul_one]
    congr 3
    funext i
    congr 2
    funext j
    exact hj i j
  let ix'' : (Σ a : Fin (S.T - S.D), MonoDeg (Fin S.D) a × Fin δ) ↪ Fin d' :=
    (Equiv.sigmaProdDistrib (fun a : Fin (S.T - S.D) => MonoDeg (Fin S.D) a) (Fin δ)).symm.toEmbedding.trans ix'
  have hv : ∀ q, v (ix'' q) ∈ Φ.U q.1 := fun q => (hsym q.1 q.2.1 q.2.2).choose
  let J : Finset (Fin d') := Finset.univ.filter fun k => k ∉ Set.range ix'
  have hJ : ∀ k ∈ J, k ∉ Set.range ix'' ∧ v k ∈ Φ.U (S.T - S.D) := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    refine ⟨fun ⟨q, hq⟩ => hk' ⟨_, hq⟩, hdeepU k hk' ?_⟩
    obtain ⟨k', rfl⟩ := hrange k hk'
    rw [hcolD]
  have hdet : ∀ a : Fin (S.T - S.D), (Matrix.of fun i i' : MonoDeg (Fin S.D) a × Fin δ =>
      Φ.sym a ⟨v (ix'' ⟨a, i'⟩), hv ⟨a, i'⟩⟩ i).det ≠ 0 := by
    intro a
    have heq : (Matrix.of fun i i' : MonoDeg (Fin S.D) a × Fin δ => Φ.sym a ⟨v (ix'' ⟨a, i'⟩), hv ⟨a, i'⟩⟩ i) =
        Matrix.of fun i i' : MonoDeg (Fin S.D) a × Fin δ => if i.1 = i'.1 then
          (∑ k, l k * Φ.y i.2 k) ^ (S.T - a) * (Matrix.of fun p' p => Φ.res (Φ.ι (b0 (σ0 p))) p') i.2 i'.2 else 0 := by
      ext i i'
      rw [Matrix.of_apply, Matrix.of_apply]
      refine ((hsym a i'.1 i'.2).choose_spec i.1 i.2).trans ?_
      by_cases h : i.1 = i'.1
      · rw [if_pos (congrArg Subtype.val h), if_pos h]; rfl
      · rw [if_neg (fun h' => h (Subtype.ext h')), if_neg h]
    rw [heq]
    exact GlobalTheory.T.det_blockSymbolMatrix_ne_zero' E _ δ _ _ _ hl hσ0
  have hrspec : ∀ k : J, ∃ k', e1 (Sum.inr k') = k.1 := fun k => hrange k.1 (Finset.mem_filter.1 k.2).2
  choose f hf using hrspec
  have hfinj : Function.Injective f := fun k1 k2 h => Subtype.ext (by rw [← hf k1, ← hf k2, h])
  have hJind : LinearIndependent E (fun k : J => v k) := by
    have h1 := hindD.comp f hfinj
    convert h1 using 1
    funext k
    simp only [Function.comp]
    rw [← hvD, hf k]
  have hall := GlobalTheory.T.linearIndependent_of_filtration_symbol_det_ne_zero E A' (S.T - S.D) d' (fun a => MonoDeg (Fin S.D) a × Fin δ) Φ.U (fun a => Φ.sym a)
    (fun a ha => Φ.le a ha) (fun a x => Φ.ker a a.2 x) ix'' J v hv hJ hdet hJind
  have hcover : ∀ k, k ∈ Set.range ix'' ∨ k ∈ J := by
    intro k
    by_cases hk : k ∈ Set.range ix'
    · obtain ⟨q, rfl⟩ := hk
      left
      exact ⟨Equiv.sigmaProdDistrib _ _ q, by simp [ix'']⟩
    · right
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
  have hind' : LinearIndependent E v :=
    hall.comp (fun k => ⟨k, hcover k⟩) (fun a a' h => congrArg Subtype.val h)
  have hw : LinearIndependent E (fun k : Fin rT => Φ.ι (bT k : A)) := Φ.indep rT (fun k => bT k) bT.linearIndependent
  have hmemT : ∀ k, v k ∈ Submodule.span E (Set.range fun k : Fin rT => Φ.ι (bT k : A)) := by
    obtain ⟨c', -, hc'⟩ := GlobalTheory.T.hermitianMultiplicationFlat_columns_eval F A S hS E A' s' δ Φ d b c hc
    intro k
    rw [← span_basis F E A A' Φ.ι (S.V S.T) rT bT]
    exact (hc' (col' k) (join s' l)).1
  obtain ⟨K, hK, hindK⟩ := GlobalTheory.T.exists_independent_completion E A' d' rT v _ hind' hw hmemT
  have hrT : rT = d := by simpa using Fintype.card_congr (bT.indexEquiv b)
  have hZ : Fintype.card (Fin d' ⊕ K) = d := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hK, hrT]
  let e2 : (Fin d' ⊕ K) ≃ Fin d := Fintype.equivFinOfCardEq hZ
  let colT : K → S.Col := fun k => ⟨S.T, 0, Nat.add_zero _, Fin.elim0, bT k⟩
  let col : Fin d → S.Col := fun k => Sum.elim col' colT (e2.symm k)
  let ix : X ↪ Fin d := (ix'.trans (⟨Sum.inl, Sum.inl_injective⟩ : Fin d' ↪ (Fin d' ⊕ K))).trans e2.toEmbedding
  have hcol1 : ∀ k', col (e2 (Sum.inl k')) = col' k' := fun k' => by
    show Sum.elim col' colT (e2.symm (e2 (Sum.inl k'))) = _
    rw [Equiv.symm_apply_apply]; rfl
  have hcol2 : ∀ k', col (e2 (Sum.inr k')) = colT k' := fun k' => by
    show Sum.elim col' colT (e2.symm (e2 (Sum.inr k'))) = _
    rw [Equiv.symm_apply_apply]; rfl
  have hcolX' : ∀ q, col' (e1 (Sum.inl q)) = colX q := hcolX
  have hixe : ∀ q, ix q = e2 (Sum.inl (ix' q)) := fun q => rfl
  have hTD : S.T ≠ S.D := by omega
  have hT0 : S.T ≠ 0 := by omega
  have hD0 : S.D ≠ 0 := by omega
  refine ⟨col, m, ix, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun q => by rw [hixe, hcol1]; exact hshape'.x_j q, fun q => by rw [hixe, hcol1]; exact hshape'.x_vec q,
      fun q => by rw [hixe, hcol1]; exact hshape'.x_type q, fun k hk => ?_⟩
    obtain ⟨z, rfl⟩ := e2.surjective k
    rcases z with k' | k'
    · rw [hcol1]
      exact hshape'.rest k' (fun ⟨q, hq⟩ => hk ⟨q, by rw [hixe, hq]⟩)
    · right; rw [hcol2]
  · intro k
    obtain ⟨z, rfl⟩ := e2.surjective k
    rcases z with k' | k'
    · rw [hcol1]
      obtain ⟨z', rfl⟩ := e1.surjective k'
      rcases z' with q | k''
      · rw [hcolX']
        refine ⟨(hb0 _).1, fun σ => ?_⟩
        show _ ≤ if (0 : ℕ) = 0 then S.Lam0 else _
        rw [if_pos rfl]
        exact (hb0 _).2 σ
      · rw [hcolD]
        refine ⟨(hbD _).1, fun σ => ?_⟩
        show _ ≤ if S.D = 0 then S.Lam0 else if S.D = S.D then S.LamD else S.LamT
        rw [if_neg hD0, if_pos rfl]
        exact (hbD _).2 σ
    · rw [hcol2]
      refine ⟨(hbT _).1, fun σ => ?_⟩
      show _ ≤ if S.T = 0 then S.Lam0 else if S.T = S.D then S.LamD else S.LamT
      rw [if_neg hT0, if_neg hTD]
      exact (hbT _).2 σ
  · rw [← hrank, ← hn, Finset.card_filter, ← e2.sum_comp, Fintype.sum_sum_type]
    simp only [hcol1, hcol2]
    rw [← e1.sum_comp, Fintype.sum_sum_type]
    simp only [hcolX', hcolD]
    simp [colX, colD, colT, hTD, hD0.symm]
  · apply GlobalTheory.T.det_columns_ne_zero_of_pointValues_independent F A S hS E A' s' δ Φ d b c hc col (join s' l)
    have heq : (fun k => word Φ.mul (fun q j => join s' l ((col k).β q, j)) (Φ.ι (col k).x)) =
        (Sum.elim v fun k : K => Φ.ι (bT k : A)) ∘ e2.symm := by
      funext k
      obtain ⟨z, rfl⟩ := e2.surjective k
      rcases z with k' | k'
      · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, hcol1]
      · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, hcol2]
        show word Φ.mul (fun q j => join s' l ((Fin.elim0 q : Fin (S.D + 1)), j)) (Φ.ι (bT k' : A)) = _
        simp [word]
    rw [heq]
    exact hindK.comp _ e2.symm.injective
end GlobalTheory.HSShort.ChooseCols
