-- Prove2me | solution 1 for GlobalTheory.HeightDefinite.heights_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:50:22.479367+00:00
-- url     : https://prove2.me/submissions/733c86fa-970e-405b-a488-5bc229eaecde

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_46.hex_91.Def_Formalism_LocalToGlobal_ProjectiveLattices_HtXfer
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_fa.hex_35.Def_Formalism_LocalToGlobal_ProjectiveLattices_ProdInLatPf
import Definitions.hex_99.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LawBddDataOf
import Definitions.hex_ad.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeightZZeroEqTwoSmulSubSelf
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_c7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExtendByZeroConstMul
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_ca.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCBaseValAtCx
import Definitions.hex_d2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_KapDivFinStLocDataOf
import Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NotGoodConj
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormConjugatePointsEqPointwise
import Definitions.hex_1b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormsContinuousAlongEmbeddingFamilies
import Definitions.hex_59.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupBddAndSupREqSupN
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsReadingDensKNrmTieU
import Definitions.hex_6d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RamOverZRealPos
import Definitions.hex_5e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IndependentDifferentialsRatiosOfTrdegValues
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrdTiesOfPins
import Definitions.hex_b4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LengthsAtPrimesLeFunctionFieldDataOfCurveStatement
import Definitions.hex_16.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ChosenFormsRestrictBasisFunctionField
import Definitions.hex_1c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeightInequalityDefiniteLiftIndex
import Theorems.hex_e3.hex_93.Thm_GlobalTheory_HeightDefinite_wtZ_wsmul
import Theorems.hex_65.hex_4b.Thm_GlobalTheory_HeightDefinite_weightSumVector_secondGeneratorWeight_definite
import Theorems.hex_9c.hex_93.Thm_GlobalTheory_HeightDefinite_exists_wsize
import Theorems.hex_04.hex_35.Thm_GlobalTheory_HeightDefinite_nzAt_of_nonZeroComp
import Theorems.hex_bc.hex_77.Thm_GlobalTheory_HeightDefinite_exists_comb
import Theorems.hex_4d.hex_e7.Thm_GlobalTheory_HeightDefinite_one_le_del
import Theorems.hex_dd.hex_1a.Thm_GlobalTheory_HeightDefinite_secondHeightLaw_of_regularUniformisation
import Theorems.hex_ce.hex_8c.Thm_GlobalTheory_HeightDefinite_exists_htI2et
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b1.hex_ef.Thm_Formalism_L2_PjFree_cusp_le_sec
import Theorems.hex_08.hex_3a.Thm_Formalism_L2_PjFree_goodEmb_iff
import Theorems.hex_63.hex_4d.Thm_Formalism_L2_PjFree_isUnf_ofPj
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_e7.hex_34.Thm_Formalism_L2_Pj_fnFG_of
import Theorems.hex_6c.hex_6c.Thm_Formalism_L2_Pj_height_F1_of_data
import Theorems.hex_22.hex_c3.Thm_Formalism_L2_Pj_height_H1_of_data
import Theorems.hex_64.hex_d3.Thm_Formalism_L2_Pj_htLAM_of
import Theorems.hex_8f.hex_92.Thm_Formalism_L2_Pj_lawA13_of_data
import Theorems.hex_39.hex_90.Thm_Formalism_L2_Pj_prodInLat_of_wtZ
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_07.hex_7f.Thm_GlobalTheory_BigRec_independent_differentials_ratios_cusp_forms_trdeg
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_f1.hex_f2.Thm_GlobalTheory_Forms_IsBalanced_right
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_96.hex_c9.Thm_GlobalTheory_FrameNorm_Existence_exists_pinned
import Theorems.hex_91.hex_ef.Thm_GlobalTheory_FrameNorm_RecSup_supBdd_and_supR_eq_supN
import Theorems.hex_e6.hex_10.Thm_GlobalTheory_FrameNorm_fnConj_valAtCx_nrmC_eq_ptNorm
import Theorems.hex_67.hex_fa.Thm_GlobalTheory_FrameNorm_nrmAlong_of_fnPin
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_89.hex_11.Thm_GlobalTheory_GaloisDescent_contract_smul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_GaloisDescent_mem_rationalPart
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_GaloisDescent_quotientEquivOfMapEq_tmul
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_GaloisDescent_rationalPart_baseChange
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_GaloisDescent_twist_id
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_GenericSectionBasis_exists_comb
import Theorems.hex_e9.hex_57.Thm_GlobalTheory_GermJets_exists_comb
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_91.hex_7f.Thm_GlobalTheory_HeightDefinite_Basis_chosenForms_restrict_basis_functionField
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_HeightDefinite_Generic_exists_reading_densK_nrmTieU
import Theorems.hex_2c.hex_d2.Thm_GlobalTheory_HeightDefinite_Generic_supPTGe_of_fnPin
import Theorems.hex_cc.hex_e0.Thm_GlobalTheory_HeightDefinite_Ties_ordTies_of_pins
import Theorems.hex_76.hex_ad.Thm_GlobalTheory_HeightDefinite_exists_htConcl
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_HeightDefinite_heights_of_first
import Theorems.hex_64.hex_54.Thm_GlobalTheory_HeightDefinite_htI2be_dat
import Theorems.hex_0f.hex_b9.Thm_GlobalTheory_HeightDefinite_htSup_dat
import Theorems.hex_42.hex_10.Thm_GlobalTheory_HeightDefinite_lawBdd_dat
import Theorems.hex_a5.hex_e5.Thm_GlobalTheory_HeightDefinite_log_sup_le
import Theorems.hex_98.hex_80.Thm_GlobalTheory_HeightDefinite_wt_et
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_16.hex_cd.Thm_GlobalTheory_OneBasis_ShortSum_sum_comp
import Theorems.hex_84.hex_07.Thm_GlobalTheory_OneBasis_UnifLoc_sum_comp
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_e4.hex_30.Thm_GlobalTheory_PinNum_numerics_of_pins
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_f0.hex_f5.Thm_GlobalTheory_Reg_exists_cBase_valAtCx
import Theorems.hex_2f.hex_f2.Thm_GlobalTheory_Reg_kap_divFin_stLoc_dataOf
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_aa.hex_4d.Thm_GlobalTheory_RigidGeneric_exists_comb
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_9c.hex_41.Thm_GlobalTheory_SaturatedSections_exists_comb
import Theorems.hex_84.hex_33.Thm_GlobalTheory_SecLimit_exists_comb
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_30.hex_cd.Thm_GlobalTheory_SegreCoord_exists_comb
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_0a.hex_65.Thm_GlobalTheory_T_lengths_at_primes_le_functionField_data_of_curve
import Theorems.hex_06.hex_82.Thm_GlobalTheory_TermSize_exists_comb
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_9d.hex_05.Thm_GlobalTheory_ThetaToObj_exists_comb
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_TwistBC_exists_comb
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_2b.hex_af.Thm_GlobalTheory_UU_ExpTotal_exists_comb
import Theorems.hex_19.hex_be.Thm_GlobalTheory_UU_SchurComp_exists_comb
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_df.hex_e9.Thm_GlobalTheory_ZH_AbPol_exists_comb
import Theorems.hex_a1.hex_85.Thm_GlobalTheory_ZH_AdaptedSpan_exists_comb
import Theorems.hex_02.hex_05.Thm_GlobalTheory_ZH_LinkMatrix_exists_comb
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_a0.hex_ec.Thm_GlobalTheory_coe_sphereRotation
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_03.hex_86.Thm_GlobalTheory_gaussAddValFrac_algebraMap
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_6e.hex_6a.Thm_GlobalTheory_numerical_h_one_of_weighted_bound
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b3.hex_84.Thm_GlobalTheory_powerSeriesPrimeX_asIdeal
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_9e.hex_46.Thm_P2M_Formalism_L2_Pj_lawA3__of_870337d911ac
import Theorems.hex_31.hex_6b.Thm_P2M_Formalism_L2_Pj_meanK_mono__4cdf7a0dca76
import Theorems.hex_83.hex_74.Thm_P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
attribute [local simp] BlockPoly.translEquiv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.ChartRing.evalAdic_C
attribute [local simp] GlobalTheory.ChartRing.evalAdic_X
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.GaloisDescent.contract_smul
attribute [local simp] GlobalTheory.GaloisDescent.mem_rationalPart
attribute [local simp] GlobalTheory.GaloisDescent.quotientEquivOfMapEq_tmul
attribute [local simp] GlobalTheory.GaloisDescent.rationalPart_baseChange
attribute [local simp] GlobalTheory.GaloisDescent.twist_id
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_sphereRotation
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.gaussAddValFrac_algebraMap
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powerSeriesPrimeX_asIdeal
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GlobalTheory.torusCoord_apply
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.GaussGen.translSEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HeightDefinite
namespace GlobalTheory.HeightDefinite
theorem _root_.solution :
    ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) [Fintype (Comp (T.Q.Xo j) T.Q.c)] (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (S : Scal (recB h.toLawsCore)) (g0 : (recB h.toLawsCore).Cusp j wF), CurveHyp h j hj hG ka wL wF G S g0 → GenValInjSt h j hG → CompSplitSt h j hG → BIRSt h j hj hG G → ∀ (y : ∀ la, PtsG G la → (extAll h j hj).Pt' la) (hw : ∀ la ζ, FromW (E := extAll h j hj) (hM := intAtExt_extAll h j hj) ζ (y la ζ)), (∀ la, (secQ (E := extAll h j hj) (hM := intAtExt_extAll h j hj) (y la) (fun ζ => (hw la ζ).toSecPt) g0).InCurve) → (∀ la, (secQ (E := extAll h j hj) (hM := intAtExt_extAll h j hj) (y la) (fun ζ => (hw la ζ).toSecPt) g0).InTie S) → j = D.R.m → FnAlgClosed (T.Q.Xo j) T.Q.c → 3 ≤ WeightFamilies.dimY D j → 0 < wL.n → (∀ la, InBasis G la) → ∀ (large₂ : SizeData₂ D) (Gc PH Prw Pet PN' PP0' PI4' tableLineDegreeFive tableLineDegreeTwo POb CL AL : ℝ) (nus : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO) → ℝ) (w2 : WeightFamilies.Wt D j) (t2 : (recB h.toLawsCore).Cusp j w2), G.TiedW S Gc Prw → G.TiedTh S Gc → (∀ i, G.th' i ∈ (recB h.toLawsCore).Mlat j wF) → IsG2 wL wF w2 → t2 ∈ (recB h.toLawsCore).Mlat j w2 → (recPlus h j hj).NonZeroComp w2 t2 → (∀ σ, Real.log ((recB h.toLawsCore).supN j w2 σ t2) ≤ PI4' * (WeightFamilies.dimY D j : ℝ) * wL.size) → WeightedPrimeSumBoundAlt large₂ (recPJ h j hj) wL nus → WeightAlgebra.PN D large₂ ≤ PN' → LAMwAt large₂ (recB h.toLawsCore) j (wsmul (8 * ((WeightFamilies.dimY D j + 2) * G.N) ^ 2 * (WeightFamilies.dimY D j + 1) * G.del * (1 + ⌈POb⌉₊)) wL) CL AL → LamConst j large₂ CL AL (wsmul (8 * ((WeightFamilies.dimY D j + 2) * G.N) ^ 2 * (WeightFamilies.dimY D j + 1) * G.del * (1 + ⌈POb⌉₊)) wL) PP0' (8 * ((WeightFamilies.dimY D j + 2) * G.N) ^ 2 * (WeightFamilies.dimY D j + 1) * G.del * (1 + ⌈POb⌉₊)) wL.size → 1 ≤ wL.size → (WeightAlgebra.DF wL : ℝ) ≤ wL.size → Real.log G.N + 1 / 2 ≤ Prw * (wL.size - 1) → Real.log (Module.finrank ℚ T.Q.c.F) ≤ POb → Real.log (|(NumberField.discr T.Q.c.F : ℝ)| ^ (1 / (Module.finrank ℚ T.Q.c.F : ℝ))) ≤ POb → 1 ≤ PN' → 1 ≤ PP0' → 1 ≤ Gc → 1 ≤ PI4' → 1 ≤ Pet → 1 ≤ tableLineDegreeFive → 1 ≤ tableLineDegreeTwo → 1 ≤ Prw → 1 ≤ POb → PH = 2 * (PP0' + PN' + tableLineDegreeFive + tableLineDegreeTwo + PI4' + Prw) + Gc → (∀ la, ∀ v ∈ valSet (T.Q.Xo j) T.Q.c (algCls (T.Q.Xo j) T.Q.c) la, (⨅ k, v (G.w k).1) ≤ (nus la : EReal)) → (∀ σ, GoodEmb T.Q.c σ → ∀ (k : (T.U j σ).Comp) (x : ReciprocityTheory.ChartRestriction.G.FD.Frame ((T.U j σ).X k).Ψ D.R.r), x ∈ ((T.U j σ).X k).dom → -Real.log (Real.sqrt (∑ k', recNrm (T.U j σ) (xiR D) (wtA wL) wL.n (G.w k').1 k x ^ 2)) ≤ tableLineDegreeFive * (WeightAlgebra.DF wL : ℝ)) → Heights (fun la => (secQ (E := extAll h j hj) (hM := intAtExt_extAll h j hj) (y la) (fun ζ => (hw la ζ).toSecPt) g0)) Gc PH Prw Pet := by
  intro D T h j hj hG _ ka wL wF G S g0 hH hV hC hB y hw hcur htie hjm hac hD3 _ hbas large₂ Gc PH Prw Pet PN' PP0' PI4'
    tableLineDegreeFive tableLineDegreeTwo POb CL AL nus w2 t2 hTW hTT hthM hG2 ht2M ht2N ht2S hH1w hPN hlam hlc hL1 hDF hrw hnK hrd
    gPN gPP0 gGc gPI4 _ gP14 gP16 gPrw gPO hPH hval harch
  classical
  have hgt : GenFromTest (T.Q.Xo j) T.Q.c hG := fun Z => h.allTest j hj (Om Z) (genFr hG Z)
  obtain ⟨hkfg, -, htr, hne, δ, hTQ, hTQZ, hTO, hT, hFr⟩ := Ties.ordTies_of_pins D T.Q h.pins j hj hG
  have hreg := h.reg j hj
  obtain ⟨-, -, -, hx, -, -, hrk⟩ := GlobalTheory.PinNum.numerics_of_pins D T.Q h.pins
  obtain ⟨-, -, hdim⟩ := hrk j hj
  have hfg := fnFG_of (T.Q.Xo j) T.Q.c hkfg
  have hU : ∀ σ, Formalism.L2.PjFree.GoodEmb T.Q.c σ →
      Formalism.L2.PjFree.IsUnf (Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) := fun σ hσ =>
    (Formalism.L2.PjFree.isUnf_ofPj _).2 (h.unf j hj σ ((Formalism.L2.PjFree.goodEmb_iff σ).1 hσ))
  obtain ⟨fn, hpin, hfn⟩ := GlobalTheory.FrameNorm.Existence.exists_pinned _ _ _ _ _ _ _ _ hU _ hx
  obtain ⟨yP, hyP, hcx, -⟩ := GlobalTheory.Reg.exists_cBase_valAtCx _ _ _ _ (T.Q.Xo j) T.Q.c
    (GlobalTheory.Reg.evLaws_genFr_atlas _ _ _ _ (T.Q.Xo j) T.Q.c).1 hG
  have hconj := (GlobalTheory.FrameNorm.fnConj_valAtCx_nrmC_eq_ptNorm _ _ _ _ _ _ _ _ hU _ fn hx hpin hG yP hyP).1
  obtain ⟨-, hsup, -⟩ := GlobalTheory.FrameNorm.RecSup.supBdd_and_supR_eq_supN D T h j hj fn hpin
  obtain ⟨-, -, -, hnt⟩ := Generic.exists_reading_densK_nrmTieU D T.toCore h.toLawsCore j hj fn hpin
    hG yP hyP
  have hcusp : ∀ (w : WeightFamilies.Wt D j) (F : (recB h.toLawsCore).Cusp j w),
      F.1 ∈ cusp (T.Q.Xo j) T.Q.c (T.U j) (wtA w) w.n := fun w F => cutR_le T.C j w F.2
  have hsec : ∀ (w : WeightFamilies.Wt D j) (F : (recB h.toLawsCore).Cusp j w),
      F.1 ∈ sec (T.Q.Xo j) T.Q.c (wtA w) w.n := fun w F => cusp_le_sec _ _ _ _ _ (hcusp w F)
  have hint : ∀ (w : WeightFamilies.Wt D j) (F : (recB h.toLawsCore).Cusp j w), F ∈ (recB h.toLawsCore).Mlat j w →
      IntAlg F.1 := fun _ _ hF => hF
  have hNZ : ∀ (w : WeightFamilies.Wt D j) (F : (recB h.toLawsCore).Cusp j w), NZSome hG F.1 ∨ F.1 = 0 := by
    intro w F
    by_cases h0 : NZSome hG F.1
    · exact Or.inl h0
    · right
      rw [hV w F fun Z => by_contra fun hZ => h0 ⟨Z, hZ⟩]
      rfl
  have hBig := hH.2.1
  have hk0 : ∀ Z, ∃ k, evC hG Z (G.w k).1 ≠ 0 := fun Z => (hBig.2 Z).imp fun _ hk => hk.1
  obtain ⟨N, hN⟩ : ∃ N, G.N = N + 1 := by
    obtain ⟨Z⟩ := hne
    obtain ⟨k, -⟩ := hk0 Z
    exact ⟨G.N - 1, by have := k.2; omega⟩
  obtain ⟨e⟩ : Nonempty (Fin (N + 1) ≃ Fin G.N) := ⟨finCongr hN.symm⟩
  obtain ⟨jc, hwb⟩ : ∃ jc : Comp (T.Q.Xo j) T.Q.c → Fin (N + 1), ∀ Z, evC hG Z (G.w (e (jc Z))).1 ≠ 0 := by
    choose k hk using hk0
    exact ⟨fun Z => e.symm (k Z), fun Z => by rw [e.apply_symm_apply]; exact hk Z⟩
  obtain ⟨et, hetM, hetN⟩ := exists_comb h j hG G.w hTW.2.1 hk0
  have ht2Z : NZAt hG t2.1 := nzAt_of_nonZeroComp h j hj hG hgt hV hC G hBig t2 ht2N
  obtain ⟨ws, hwL, hwF⟩ := exists_wsize h.pins.1 wL wF
  obtain ⟨hnu, hnus⟩ := GlobalTheory.numerical_h_one_of_weighted_bound D T h j hj large₂ wL nus hH1w
  have huta2 := weightSumVector_secondGeneratorWeight_definite hG2
  obtain ⟨Pet', gPet, hI2et⟩ := exists_htI2et hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' tableLineDegreeFive tableLineDegreeTwo Prw POb
  have hnz : NoCommonZero (T.Q.Xo j) T.Q.c fun k => (G.w (e k)).1 := by
    intro k _ _ _ y
    obtain ⟨i, hi⟩ := hBig.1 k y
    exact ⟨e.symm i, by simpa only [e.apply_symm_apply] using hi⟩
  have hcomb : CombAlg (T.Q.Xo j) T.Q.c (fun k => (G.w (e k)).1) et.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) (0 / (2 * ((1 : ℕ) : ℝ))) := by
    intro la v hv
    refine ⟨hint _ _ hetM la v hv, fun _ => ?_⟩
    rw [zero_div, EReal.coe_zero, zero_mul, add_zero, hnus, e.iInf_comp (g := fun k => v (G.w k).1)]
    exact hval la v hv
  have hpl : Nonempty (HeightOneSpectrum (𝓞 T.Q.c.F)) := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝓞 T.Q.c.F)
    exact ⟨⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField _)⟩⟩
  have hwd : ∀ k, (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb).w (e.symm k) = valC hG (wtA wL) wL.n (G.w k).1 := fun k => by
    show valC hG (wtA wL) wL.n (G.w (e (e.symm k))).1 = _
    rw [e.apply_symm_apply]
  have hwd0 : ∀ Z, (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb).w ((dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb).jc Z) Z ≠ 0 := fun Z => valC_ne_zero (hwb Z)
  have ha1 : A1Bigness (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb) :=
    GlobalTheory.BigRec.independent_differentials_ratios_cusp_forms_trdeg D T h j hj hG ka wL wF G (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb) e.symm rfl hwd hwd0 hBig.2
  obtain ⟨la0⟩ := id hpl
  obtain ⟨eδ, ha4'⟩ := Basis.chosenForms_restrict_basis_functionField D T h j hj hG ka wL wF G S g0 la0 (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb) e.symm rfl hwd hwd0 hH (hbas la0)
  have ha4 : A4Selection (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb) eδ := ha4' eδ (fun _ => rfl) rfl
  have hdel : (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb).del = G.del := Fin.equiv_iff_eq.1 ⟨eδ⟩
  obtain ⟨-, -, hdiv, hst⟩ := GlobalTheory.Reg.kap_divFin_stLoc_dataOf _ _ _ _ _ _ hG δ fn yP (WeightFamilies.dimY D j) N 0 1 1 0 (wtA wL, wL.n) (wtA wF, wF.n) (wtA wL, wL.n) (wtA wL, wL.n) (wtA wL, wL.n) (0, 0) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) 0 Fin.elim0 (wtA wF, wF.n) 0 Fin.elim0 ∅ et.1 1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) (fun _ _ _ => 0) ws (WeightAlgebra.DF wL : ℝ) PN' 1 1 PP0' 1 Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb 0 0 (by omega) hdim.symm hwb ha1
  have ha3 : LawA3' (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb) := lawA3'_of _ δ (fun _ _ => rfl) hdiv (hFr _ hdiv)
  have ha13 : A13Measurable (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb) := lawA13_of_data hG δ fn yP (WeightFamilies.dimY D j) N 0 1 1 0 (wtA wL, wL.n) (wtA wF, wF.n) (wtA wL, wL.n) (wtA wL, wL.n) (wtA wL, wL.n) (0, 0) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) 0 Fin.elim0 (wtA wF, wF.n) 0 Fin.elim0 ∅ et.1 1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) (fun _ _ _ => 0) ws (WeightAlgebra.DF wL : ℝ) PN' 1 1 PP0' 1 Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb 0 0
    ((GlobalTheory.FrameNorm.nrmAlong_of_fnPin _ _ _ _ _ _ _ _ hU _ fn hx hpin hG yP hyP).2 _ _ _ _ _ hst htr hwb)
  have hbdd := lawBdd_dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb hcx huta2 (fun k => hsec _ _) (fun k => (hsup _ _).1) (fun k => hsec _ _)
    (fun k => (hsup _ _).1) (hsec _ _) (hsup _ _).1 (hsec _ _) (hsup _ _).1
  have ha2 := secondHeightLaw_of_regularUniformisation hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb hreg hgt hT hTQ (dom_wtA wL) (dom_wtA wF) (dom_wtA w2)
    (fun k => hcusp _ _) (fun k => hint _ _ (hTW.2.1 _)) (fun k => hcusp _ _) (fun k => hint _ _ (hthM _))
    (hcusp _ _) (hint _ _ hetM) hetN (hcusp _ _) (hint _ _ ht2M) ht2Z huta2
  have hnum : NumOK (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb) := by
    refine ⟨hD3, le_rfl, le_rfl, le_rfl, zero_le_one, ?_, hL1.trans hwL.ge, hDF.trans hwL.ge, ?_, hnK, hrd,
      gPN, le_rfl, le_rfl, gPP0, le_rfl, gGc, gPI4, gPet, gP14, gP16, gPrw, gPO⟩
    · show (0 : ℝ) * _ ≤ 1 / 2
      norm_num
    · show Real.log (N + 1 : ℕ) + 1 / 2 ≤ Prw * (ws (wtZ (wtA wL) wL.n) - 1)
      rw [hwL, ← hN]
      exact hrw
  have hnu' : NumericalH1Condition T.Q.c (fun la => nus la / (ramOverZ la : ℝ)) PN' (ws (wtZ (wtA wL) wL.n)) := by
    refine ⟨hnu.1, hnu.2.1, hnu.2.2.trans ?_⟩
    rw [hwL]
    exact mul_le_mul_of_nonneg_right hPN (by linarith)
  have hH1 : (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb).FinitePlaceHyp := height_H1_of_data hG δ fn yP (WeightFamilies.dimY D j) N 0 1 1 0 (wtA wL, wL.n) (wtA wF, wF.n) (wtA wL, wL.n) (wtA wL, wL.n) (wtA wL, wL.n) (0, 0) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) 0 Fin.elim0 (wtA wF, wF.n) 0 Fin.elim0 ∅ et.1 1 t2.1 (fun la => nus la / (ramOverZ la : ℝ)) (fun _ _ _ => 0) ws (WeightAlgebra.DF wL : ℝ) PN' 1 1 PP0' 1 Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb 0 0 (T.U j) hreg (dom_wtA wL) (dom_wtA wL)
    (fun k => hcusp _ _) (hcusp _ _) hnz hetN hwb (wt_et _) le_rfl hcomb _ _ _ hTO hnu'
  have hF1d : (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb).TrivialPlaceHyp := height_F1_of_data hG δ fn yP (WeightFamilies.dimY D j) N 0 1 1 0 (wtA wL, wL.n) (wtA wF, wF.n) (wtA wL, wL.n) (wtA wL, wL.n) (wtA wL, wL.n) (0, 0) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) 0 Fin.elim0 (wtA wF, wF.n) 0 Fin.elim0 ∅ et.1 1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) (fun _ _ _ => 0) ws (WeightAlgebra.DF wL : ℝ) PN' 1 1 PP0' 1 Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb 0 0 (T.U j) hreg hTQZ (dom_wtA wL) (dom_wtA wL)
    (fun k => hcusp _ _) (hcusp _ _) hnz hetN (wt_et _) le_rfl _ hcomb
  have hn96 : (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb).n96 = (8 * ((WeightFamilies.dimY D j + 2) * G.N) ^ 2 * (WeightFamilies.dimY D j + 1) * G.del * (1 + ⌈POb⌉₊)) := by
    show 8 * ((WeightFamilies.dimY D j + 2) * (N + 1)) ^ 2 * (WeightFamilies.dimY D j + 1) * (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb).del * (1 + ⌈POb⌉₊) = _
    rw [hdel, ← hN]
  have hn1 : 1 ≤ (8 * ((WeightFamilies.dimY D j + 2) * G.N) ^ 2 * (WeightFamilies.dimY D j + 1) * G.del * (1 + ⌈POb⌉₊)) := by
    have h1 := one_le_del hne _ _ ha4
    rw [hdel] at h1
    have h2 : 0 < G.N := by omega
    have h3 : 0 < G.del := h1
    exact Nat.succ_le_of_lt (by positivity)
  have hLAM : (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb).HtLAM := by
    refine htLAM_of h.toLawsCore j hG δ fn yP (WeightFamilies.dimY D j) N 0 1 1 0 (wtA wL, wL.n) (wtA wF, wF.n) (wtA wL, wL.n) (wtA wL, wL.n) (wtA wL, wL.n) (0, 0) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) 0 Fin.elim0 (wtA wF, wF.n) 0 Fin.elim0 ∅ et.1 1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) (fun _ _ _ => 0) ws (WeightAlgebra.DF wL : ℝ) PN' 1 1 PP0' 1 Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb 0 0 large₂ CL AL (wsmul (8 * ((WeightFamilies.dimY D j + 2) * G.N) ^ 2 * (WeightFamilies.dimY D j + 1) * G.del * (1 + ⌈POb⌉₊)) wL) hgt ?_ hlam ?_
      (Generic.supPTGe_of_fnPin D T.toCore h.toLawsCore j hj fn hpin hG yP hyP _) ?_
    · exact (wtZ_wsmul _ _).trans (congrArg (fun n : ℕ => n • wtZ (wtA wL) wL.n) hn96.symm)
    · have h1 := prodInLat_of_wtZ h.toLawsCore j hj (fun k => (G.w (e k)).1) wL _ _
        (fun k => ⟨G.w (e k), hTW.2.1 _, rfl⟩) hn1 (wtZ_wsmul _ _)
      exact Eq.mp (congrArg (ProdInLat h.toLawsCore j (wsmul (8 * ((WeightFamilies.dimY D j + 2) * G.N) ^ 2 * (WeightFamilies.dimY D j + 1) * G.del * (1 + ⌈POb⌉₊)) wL) fun k => (G.w (e k)).1) hn96.symm) h1
    · exact Eq.mp (congrArg₂ (LamConst j large₂ CL AL (wsmul (8 * ((WeightFamilies.dimY D j + 2) * G.N) ^ 2 * (WeightFamilies.dimY D j + 1) * G.del * (1 + ⌈POb⌉₊)) wL) PP0') hn96.symm hwL.symm) hlc
  have hSup := htSup_dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb hgt hfn hfg hcx huta2
    (fun k => hsec _ _) (fun k => (hsup _ _).1) (fun k => hNZ _ _)
    (fun k => hsec _ _) (fun k => (hsup _ _).1) (fun k => hNZ _ _) (hsec _ _) (hsup _ _).1 (hNZ _ _) G.mx
    (fun σ k => ((congrArg Real.log ((hsup _ _).2 σ)).le).trans (hTW.2.2.2.1 σ _))
    (by rw [hwL]; exact hTW.2.2.2.2)
    (fun k => by
      rw [hwF]
      simp only [(hsup wF (G.th' k)).2]
      exact (hTT k).2)
    (by rw [hwL]; positivity)
    (fun σ => by
      rw [hwL]
      exact ((congrArg Real.log ((hsup _ _).2 σ)).le).trans (ht2S σ))
  have hI2be := htI2be_dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb (T.U j) (xiR D)
    (hnt N (fun k => (G.w (e k)).1) (wtA wL, wL.n) et.1 (wtA wL, wL.n) (dom_wtA wL) (dom_wtA wL)
      (fun k => hsec _ _) (hsec _ _))
    (fun σ hσ k x hx => by
      rw [e.sum_comp fun k' => recNrm (T.U j σ) (xiR D) (wtA wL) wL.n (G.w k').1 k x ^ 2]
      exact harch σ hσ k x hx)
  obtain ⟨hd, hs, hsel, hcon⟩ := exists_htConcl hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb hgt hne hfg htr hac hwb hetN ht2Z huta2 hfn hconj hbdd ha1 ha2
    ha3 eδ ha4 hnum ha13 hH1 hF1d hLAM hSup hI2et hI2be
  have hI := GlobalTheory.T.lengths_at_primes_le_functionField_data_of_curve D T h j hj hG ka wL wF G S g0 hH hV hC hB y hw hcur htie δ hT (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb) hd hs e rfl
    (fun _ _ => rfl) rfl rfl (fun _ => rfl) eδ (fun k => by rw [hsel]; rfl) Gc PH Prw Pet
  refine heights_of_first (B := recB h.toLawsCore) (dat hG δ fn yP (WeightFamilies.dimY D j) N (wtA wL, wL.n) (wtA wF, wF.n) (wtA w2, w2.n) (fun k => (G.w (e k)).1) jc G.del (fun k => (G.th' k).1) et.1 t2.1 (nuOf T.Q.c fun la => nus la / (ramOverZ la : ℝ)) ws (WeightAlgebra.DF wL : ℝ) PN' PP0' Gc PI4' Pet' tableLineDegreeFive tableLineDegreeTwo Prw POb) hd hs G _ Gc PH Prw Pet (by omega) rfl hdel hwL rfl
    hPH.symm rfl ?_ hI hcon
  rw [← eδ.sum_comp]
  refine Finset.sum_le_sum fun k _ => ?_
  show ReciprocityTheory.ChartRestriction.G.T0.meanK (fun σ => Real.log
      (⨆ p : (Σ Z : Comp (T.Q.Xo j) T.Q.c, ReciprocityTheory.ChartRestriction.G.T0.PT (Ω := Om Z) σ),
        nrmC fn (yP p.1) (wtZ (wtA wF) wF.n) (valC hG (wtA wF) wF.n (G.th' (hd.sel k)).1 p.1) p.2)) ≤ _
  rw [hsel]
  refine (meanK_mono' fun σ => log_sup_le hfn hfg hcx (hsec _ _) (hsup _ _).1 (hNZ _ _) σ).trans (le_of_eq ?_)
  simp only [(hsup wF (G.th' (eδ k))).2]
  rfl
end GlobalTheory.HeightDefinite
