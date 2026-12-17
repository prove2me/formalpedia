-- Prove2me | solution 1 for GlobalTheory.T.graded_metric_from_flag_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:08.633774+00:00
-- url     : https://prove2.me/submissions/83d62bf5-78d8-4671-a187-46bb7bf88444

import Mathlib
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_fa.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricFromFlagFrames
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_ArInt_Model_IsConst_tens
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_9b.hex_7e.Thm_GlobalTheory_Cartier_presents_divOfRatSec
import Theorems.hex_ae.hex_70.Thm_GlobalTheory_Cartier_regAt_genericPoint
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_16.hex_45.Thm_GlobalTheory_Diag_transpose_apply
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_90.hex_a5.Thm_GlobalTheory_FibreLinInd_top_le_iff
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_FlagBundle_Par_one
import Theorems.hex_43.hex_a2.Thm_GlobalTheory_FlagBundle_mem_O_ratOf
import Theorems.hex_63.hex_57.Thm_GlobalTheory_FlagQ_flagPt_genMat
import Theorems.hex_38.hex_43.Thm_GlobalTheory_FlagZ_exists_eq_flagPt_of_isLocalRing
import Theorems.hex_9f.hex_72.Thm_GlobalTheory_FlagZ_flagPt_eq_iff_below
import Theorems.hex_e2.hex_55.Thm_GlobalTheory_FlagZ_minor_mul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_50.hex_d4.Thm_GlobalTheory_GenDescent_Compat_ratio
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_82.hex_83.Thm_GlobalTheory_HTLat_OmegaRank_Corr_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_fa.hex_ca.Thm_GlobalTheory_LevelExpansion_wchart_le
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_d0.hex_73.Thm_GlobalTheory_PeriodCompare_le_pull_iff
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_4d.hex_05.Thm_GlobalTheory_Reg_CellChart_minor_map
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_ratio
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_ce.hex_65.Thm_GlobalTheory_TuplePoint_valR_inv_unit
import Theorems.hex_f5.hex_a9.Thm_GlobalTheory_TuplePoint_valR_linComb_g
import Theorems.hex_12.hex_2a.Thm_GlobalTheory_TuplePoint_valR_mul_unit
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_TuplePoint_valR_res_unit
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_UT_CoefField_HE_ratio
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_bc.hex_5f.Thm_GlobalTheory_Weight_SemiPos_tens
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_16.hex_58.Thm_GlobalTheory_ZJ_CubeGen_range_subset_iff
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagQ
open GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagZ GlobalTheory.Cartier
section General
private theorem mem_pull_U {X Z : Scheme.{0}} (B : LB X) (f : Z ⟶ X) (c : (B.pull f).ι) (z : Z) :
    z ∈ (B.pull f).U c ↔ f z ∈ B.U (c PUnit.unit) :=
  ⟨fun h => LB.wchart_le B (fun _ : PUnit => f) c PUnit.unit h, fun h => Set.mem_iInter.2 fun _ => h⟩
private theorem le_pull_iff {X Z W : Scheme.{0}} (B : LB X) (f : Z ⟶ X) (η : W ⟶ Z) (c : (B.pull f).ι) :
    ⊤ ≤ η ⁻¹ᵁ (B.pull f).U c ↔ ⊤ ≤ (η ≫ f) ⁻¹ᵁ B.U (c PUnit.unit) :=
  ⟨fun h _ hz => (mem_pull_U B f c _).1 (h hz), fun h _ hz => (mem_pull_U B f c _).2 (h hz)⟩
private theorem le_O1_iff {X : Scheme.{0}} {C : Type} [CommRing C] {r : ℕ} {η : Sp C ⟶ X} {π : X ⟶ PSpace ℤ r}
    {v : Fin (r + 1) → C} {hv : Ideal.span (Set.range v) = ⊤}
    (e : η ≫ π = GlobalTheory.ProjSpace.pt (Int.castRingHom C) v hv) (a : PUnit → Fin (r + 1)) :
    ⊤ ≤ η ⁻¹ᵁ ((GlobalTheory.ProjSpace.O1 ℤ r).pull π).U a ↔ IsUnit (v (a PUnit.unit)) := by
  refine (le_pull_iff (GlobalTheory.ProjSpace.O1 ℤ r) π η a).trans ?_
  rw [e]
  exact GlobalTheory.Points.le_pt_preimage_chart_iff _ _ _ _
private theorem valR_O1_g {X : Scheme.{0}} {L : Type} [Field L] {r : ℕ} {η : Sp L ⟶ X} {π : X ⟶ PSpace ℤ r}
    {v : Fin (r + 1) → L} {hv : Ideal.span (Set.range v) = ⊤}
    (e : η ≫ π = GlobalTheory.ProjSpace.pt (Int.castRingHom L) v hv) (a b : PUnit → Fin (r + 1))
    (h : ⊤ ≤ η ⁻¹ᵁ (((GlobalTheory.ProjSpace.O1 ℤ r).pull π).U a ⊓ ((GlobalTheory.ProjSpace.O1 ℤ r).pull π).U b)) :
    valR η (((GlobalTheory.ProjSpace.O1 ℤ r).pull π).U a ⊓ ((GlobalTheory.ProjSpace.O1 ℤ r).pull π).U b)
      (((GlobalTheory.ProjSpace.O1 ℤ r).pull π).g a b).val = v (b PUnit.unit) / v (a PUnit.unit) := by
  have ha := (le_O1_iff e a).1 (GlobalTheory.Points.le_preimage_mono _ inf_le_left h)
  have hb := (le_O1_iff e b).1 (GlobalTheory.Points.le_preimage_mono _ inf_le_right h)
  refine (GlobalTheory.TuplePoint.valR_linComb_g η (GlobalTheory.ProjSpace.O1 ℤ r) π 1 a b h).trans ((zpow_one _).trans ?_)
  rw [e]
  have h1 : ⊤ ≤ GlobalTheory.ProjSpace.pt (Int.castRingHom L) v hv ⁻¹ᵁ
      (GlobalTheory.ProjSpace.chart ℤ r (a PUnit.unit) ⊓ GlobalTheory.ProjSpace.chart ℤ r (b PUnit.unit)) :=
    le_inf ((GlobalTheory.Points.le_pt_preimage_chart_iff _ _ _ _).2 ha) ((GlobalTheory.Points.le_pt_preimage_chart_iff _ _ _ _).2 hb)
  refine (GlobalTheory.Points.valR_res _ inf_le_left h1 (GlobalTheory.ProjSpace.ratio ℤ r (a PUnit.unit) (b PUnit.unit))).trans ?_
  refine (GlobalTheory.Points.valR_pt_ratio _ _ _ ha _).trans ?_
  rw [Ring.inverse_eq_inv, div_eq_mul_inv]
private theorem valR_tens_dual {X : Scheme.{0}} {L : Type} [Field L] (η : Sp L ⟶ X) (A B : LB X)
    (a b : A.ι × B.ι) (h : ⊤ ≤ η ⁻¹ᵁ ((A.U a.1 ⊓ B.U a.2) ⊓ (A.U b.1 ⊓ B.U b.2))) :
    valR η ((CechPic.tens A (CechPic.dual B)).U a ⊓ (CechPic.tens A (CechPic.dual B)).U b)
      ((CechPic.tens A (CechPic.dual B)).g a b).val =
      valR η (A.U a.1 ⊓ A.U b.1) (A.g a.1 b.1).val * (valR η (B.U a.2 ⊓ B.U b.2) (B.g a.2 b.2).val)⁻¹ := by
  have l₁ : (A.U a.1 ⊓ B.U a.2) ⊓ (A.U b.1 ⊓ B.U b.2) ≤ A.U a.1 ⊓ A.U b.1 := fun y h => ⟨h.1.1, h.2.1⟩
  have l₂ : (A.U a.1 ⊓ B.U a.2) ⊓ (A.U b.1 ⊓ B.U b.2) ≤ B.U a.2 ⊓ B.U b.2 := fun y h => ⟨h.1.2, h.2.2⟩
  have h₂ := GlobalTheory.Points.le_preimage_mono _ l₂ h
  refine (GlobalTheory.TuplePoint.valR_mul_unit _ h (res l₁ (A.g a.1 b.1))
    (res l₂ (B.g a.2 b.2)⁻¹)).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact GlobalTheory.TuplePoint.valR_res_unit _ l₁ h _
  · exact (GlobalTheory.TuplePoint.valR_res_unit _ l₂ h _).trans (GlobalTheory.TuplePoint.valR_inv_unit _ h₂ _)
private theorem isRatSec_of_val {X Z : Scheme.{0}} [IsIntegral Z] (B : LB X) (f : Z ⟶ X)
    (s : B.ι → Z.functionFieldˣ)
    (hs : ∀ a b, ⊤ ≤ (Z.fromSpecStalk (genericPoint Z) ≫ f) ⁻¹ᵁ (B.U a ⊓ B.U b) →
      (s a : Z.functionField) =
        valR (A := Z.functionField) (Z.fromSpecStalk (genericPoint Z) ≫ f) (B.U a ⊓ B.U b) (B.g a b).val * s b) :
    IsRatSec (B.pull f) fun c => s (c PUnit.unit) := by
  intro c c' h
  have h' : ⊤ ≤ Z.fromSpecStalk (genericPoint Z) ⁻¹ᵁ ((B.pull f).U c ⊓ (B.pull f).U c') := fun w _ => by
    have : Z.fromSpecStalk (genericPoint Z) w ∈ Set.range (Z.fromSpecStalk (genericPoint Z)) := ⟨w, rfl⟩
    rw [Scheme.range_fromSpecStalk] at this
    exact Specializes.mem_open (x := Z.fromSpecStalk (genericPoint Z) w) this (TopologicalSpace.Opens.isOpen _) h
  have e := GlobalTheory.TuplePoint.valR_linComb_g (L := Z.functionField) (Z.fromSpecStalk (genericPoint Z)) B f 1 c c' h'
  rw [zpow_one] at e
  refine (hs _ _ (le_inf ((le_pull_iff B f _ c).1 (GlobalTheory.Points.le_preimage_mono _ inf_le_left h'))
    ((le_pull_iff B f _ c').1 (GlobalTheory.Points.le_preimage_mono _ inf_le_right h')))).trans ?_
  exact congrArg (· * _) (e.symm.trans (valF_fromSpecStalk h _))
private theorem diag_minor {K : Type} [Field K] {N : ℕ} (G H : GL (Fin N) K)
    (hb : ∀ a b : Fin N, b < a → (H⁻¹ * G).1 a b = 0) (i : Fin N) (I : Rows N i.castSucc) (J : Rows N i.succ)
    (hI : minor H.1 _ I ≠ 0) (hJ : minor H.1 _ J ≠ 0) :
    minor G.1 _ I ≠ 0 ∧ minor G.1 _ J ≠ 0 ∧
      (G.1.transpose * (H.1.transpose)⁻¹) i i = minor G.1 _ J / minor G.1 _ I * (minor H.1 _ I / minor H.1 _ J) := by
  set b := (H⁻¹ * G).1 with hbdef
  have hG : G.1 = H.1 * b := by rw [hbdef, ← Units.val_mul, mul_inv_cancel_left]
  have ht : b.BlockTriangular id := fun a c h => hb a c h
  have hdet : ∏ k, b k k ≠ 0 := by
    rw [← Matrix.det_of_upperTriangular ht]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (H⁻¹ * G).isUnit).ne_zero
  have hd (k : Fin N) : b k k ≠ 0 := Finset.prod_ne_zero_iff.1 hdet k (Finset.mem_univ _)
  have hm (l : Fin (N + 1)) (K : Rows N l) :
      minor G.1 l K = minor H.1 l K * ∏ k : Fin l, b (Fin.castLE l.is_le k) (Fin.castLE l.is_le k) := by
    rw [hG, minor_mul _ _ l (fun a c h₁ h₂ => hb a c (h₁.trans_le h₂)),
      Matrix.det_of_upperTriangular (M := b.submatrix (Fin.castLE l.is_le) (Fin.castLE l.is_le))
        (fun a c h => hb _ _ h)]
    rfl
  have hp (l : Fin (N + 1)) : ∏ k : Fin l, b (Fin.castLE l.is_le k) (Fin.castLE l.is_le k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => hd _
  have hs : ∏ k : Fin i.succ, b (Fin.castLE i.succ.is_le k) (Fin.castLE i.succ.is_le k) =
      (∏ k : Fin i.castSucc, b (Fin.castLE i.castSucc.is_le k) (Fin.castLE i.castSucc.is_le k)) * b i i :=
    Fin.prod_univ_castSucc (n := i) _
  have he : G.1.transpose * (H.1.transpose)⁻¹ = b.transpose := by
    rw [hG, Matrix.transpose_mul, Matrix.mul_nonsing_inv_cancel_right]
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).1 H.isUnit
  refine ⟨by rw [hm]; exact mul_ne_zero hI (hp _), by rw [hm]; exact mul_ne_zero hJ (hp _), ?_⟩
  have := hp i.castSucc
  rw [he, hm _ I, hm _ J, hs, Matrix.transpose_apply]
  field_simp
end General
section Charts
variable {ι : Type} [Fintype ι] {N : ℕ}
private theorem flagPt_π {C : Type} [CommRing C] (g : ι → GL (Fin N) C) (τ : ι) (l : Fin (N + 1)) :
    flagPt (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd g ≫ plEmb Prod.fst Prod.snd ≫ Pi.π _ (τ, l) =
      GlobalTheory.ProjSpace.pt (Int.castRingHom C) (plVec (g τ).1 l) (span_plVec _ _) :=
  (flagPt_plEmb_assoc (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd g (Pi.π _ (τ, l))).trans (plPt_π _ _ g (τ, l))
private theorem le_gr_iff {C : Type} [CommRing C] (g : ι → GL (Fin N) C) (x : ι × Fin N) (a : (grLine x).B.ι) :
    ⊤ ≤ flagPt Prod.fst Prod.snd g ⁻¹ᵁ (grLine x).B.U a ↔
      IsUnit (plVec (g x.1).1 x.2.castSucc (a.1 PUnit.unit)) ∧ IsUnit (plVec (g x.1).1 x.2.succ (a.2 PUnit.unit)) :=
  Iff.trans ⟨fun h => ⟨fun _ hz => (h hz).1, fun _ hz => (h hz).2⟩, fun h _ hz => ⟨h.1 hz, h.2 hz⟩⟩
    (and_congr (le_O1_iff (flagPt_π g x.1 x.2.castSucc) a.1) (le_O1_iff (flagPt_π g x.1 x.2.succ) a.2))
private theorem valR_gr_g {L : Type} [Field L] (g : ι → GL (Fin N) L) (x : ι × Fin N) (a b : (grLine x).B.ι)
    (h : ⊤ ≤ flagPt Prod.fst Prod.snd g ⁻¹ᵁ ((grLine x).B.U a ⊓ (grLine x).B.U b)) :
    valR (flagPt Prod.fst Prod.snd g) ((grLine x).B.U a ⊓ (grLine x).B.U b) ((grLine x).B.g a b).val =
      plVec (g x.1).1 x.2.castSucc (b.1 PUnit.unit) / plVec (g x.1).1 x.2.castSucc (a.1 PUnit.unit) *
        (plVec (g x.1).1 x.2.succ (b.2 PUnit.unit) / plVec (g x.1).1 x.2.succ (a.2 PUnit.unit))⁻¹ :=
  (valR_tens_dual _ (flDet x.1 x.2.castSucc).B (flDet x.1 x.2.succ).B a b h).trans
    (congrArg₂ (fun s t => s * t⁻¹)
      (valR_O1_g (flagPt_π g x.1 x.2.castSucc) a.1 b.1 fun _ hz => ⟨(h hz).1.1, (h hz).2.1⟩)
      (valR_O1_g (flagPt_π g x.1 x.2.succ) a.2 b.2 fun _ hz => ⟨(h hz).1.2, (h hz).2.2⟩))
private theorem val_colRat {L : Type} [Field L] (g : ι → GL (Fin N) L) (x : ι × Fin N) (a : (grLine x).B.ι)
    (h₁ : plVec (g x.1).1 x.2.castSucc (a.1 PUnit.unit) ≠ 0) (h₂ : plVec (g x.1).1 x.2.succ (a.2 PUnit.unit) ≠ 0) :
    (colRat g x a : L) =
      plVec (g x.1).1 x.2.succ (a.2 PUnit.unit) / plVec (g x.1).1 x.2.castSucc (a.1 PUnit.unit) := by
  rw [colRat, dif_pos ⟨h₁, h₂⟩, Units.val_mk0]
private theorem colRat_trans {L : Type} [Field L] (g : ι → GL (Fin N) L) (x : ι × Fin N) (a b : (grLine x).B.ι)
    (h : ⊤ ≤ flagPt Prod.fst Prod.snd g ⁻¹ᵁ ((grLine x).B.U a ⊓ (grLine x).B.U b)) :
    (colRat g x a : L) =
      valR (flagPt Prod.fst Prod.snd g) ((grLine x).B.U a ⊓ (grLine x).B.U b) ((grLine x).B.g a b).val *
        colRat g x b := by
  obtain ⟨a₁, a₂⟩ := (le_gr_iff g x a).1 (GlobalTheory.Points.le_preimage_mono _ inf_le_left h)
  obtain ⟨b₁, b₂⟩ := (le_gr_iff g x b).1 (GlobalTheory.Points.le_preimage_mono _ inf_le_right h)
  have a₁ := a₁.ne_zero
  have a₂ := a₂.ne_zero
  have b₁ := b₁.ne_zero
  have b₂ := b₂.ne_zero
  rw [valR_gr_g g x a b h, val_colRat g x a a₁ a₂, val_colRat g x b b₁ b₂]
  field_simp
variable {Y : Var ℚ}
private theorem isRatSec_colRat (j : Y.X ⟶ Fl ι N) (x : ι × Fin N) :
    IsRatSec ((grLine x).B.pull j) fun c => colRat (genMat j) x (c PUnit.unit) := by
  refine isRatSec_of_val (grLine x).B j (colRat (genMat j) x) ?_
  have e : Y.X.fromSpecStalk (genericPoint Y.X) ≫ j = flagPt Prod.fst Prod.snd (genMat j) := flagPt_genMat j
  have h := colRat_trans (genMat j) x
  rw [← e] at h
  exact h
private theorem flagPt_genMat_eq (j : Y.X ⟶ Fl ι N) (y : Y.X) (g : ι → GL (Fin N) (Y.X.presheaf.stalk y))
    (hg : Y.X.fromSpecStalk y ≫ j = flagPt Prod.fst Prod.snd g) :
    flagPt (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd
        (fun τ => Matrix.GeneralLinearGroup.map (algebraMap (Y.X.presheaf.stalk y) Y.Fn) (g τ)) =
      flagPt Prod.fst Prod.snd (genMat j) := by
  rw [← flagPt_genMat, ← spMap_flagPt, ← hg, ← Category.assoc]
  exact congrArg (· ≫ j) (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y))
private theorem isFrame_local (j : Y.X ⟶ Fl ι N) (y : Y.X) (g : ι → GL (Fin N) (Y.X.presheaf.stalk y))
    (hg : Y.X.fromSpecStalk y ≫ j = flagPt Prod.fst Prod.snd g) :
    IsFrame j y fun τ =>
      (Matrix.GeneralLinearGroup.map (algebraMap (Y.X.presheaf.stalk y) Y.Fn) (g τ)).1.transpose := by
  have hb := (flagPt_eq_iff_below ι _ N Prod.fst Prod.snd Y.Fn _ _).1 (flagPt_genMat_eq j y g hg).symm
  set φ : Y.X.presheaf.stalk y →+* Y.Fn := algebraMap _ _ with hφ
  refine ⟨fun τ => ?_, fun τ => ?_⟩
  · have hu := (Matrix.isUnit_iff_isUnit_det _).1 (g τ).isUnit
    have hd : (Matrix.GeneralLinearGroup.map φ (g τ)).1.transpose.det = φ (g τ).1.det := by
      rw [Matrix.det_transpose]; exact (φ.map_det _).symm
    refine ⟨fun a b => mem_O_ratOf.2 ⟨(g τ).1 b a, rfl⟩, ?_, ?_, fun a b ha _ => absurd ha (Nat.not_lt_zero _)⟩
    · exact fun h => (hu.map φ).ne_zero (hd.symm.trans h)
    · refine mem_O_ratOf.2 ⟨(hu.unit⁻¹ : (Y.X.presheaf.stalk y)ˣ), ?_⟩
      refine Eq.trans ?_ (congrArg (·⁻¹) hd).symm
      exact map_units_inv φ hu.unit
  · have he : (Matrix.GeneralLinearGroup.map φ (g τ)).1.transpose * ((genMat j τ).1.transpose)⁻¹ =
        ((genMat j τ)⁻¹ * Matrix.GeneralLinearGroup.map φ (g τ)).1.transpose := by
      rw [Units.val_mul, Matrix.transpose_mul, Matrix.coe_units_inv, Matrix.transpose_nonsing_inv]
    refine ⟨fun _ _ => trivial, ?_, trivial, fun a b _ hab => ?_⟩
    · refine fun h => ((Matrix.isUnit_iff_isUnit_det _).1
        ((genMat j τ)⁻¹ * Matrix.GeneralLinearGroup.map φ (g τ)).isUnit).ne_zero ?_
      rw [← Matrix.det_transpose, ← he]
      exact h
    · exact (congrFun (congrFun he a) b).trans
        (hb τ b a ⟨(τ, ⟨b, Nat.lt_succ_of_lt b.isLt⟩), rfl, hab, le_refl _⟩)
end Charts
end GlobalTheory.FlagQ
end
end

set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
open GlobalTheory.FlagQ GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagZ GlobalTheory.Cartier
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ) (Y : GlobalTheory.ProjVar.Var ℚ) (j : Y.X ⟶ GlobalTheory.FlagZ.Fl ι N), IsPullback j Y.str (GlobalTheory.FlagZ.flStr ι N) (spMap (algebraMap ℤ ℚ)) → ∀ (E' : GlobalTheory.FlagBundle.Fr (GlobalTheory.FlagBundle.ratOf Y) (fun _ : ι => N) (fun _ => N)), (∀ y A', A' ∈ E'.S y ↔ GlobalTheory.FlagQ.IsFrame j y A') → ∃ gr : ι × Fin N → Y.Dv, (∀ x, ∃ r, GlobalTheory.Cartier.Presents (gr x) ((GlobalTheory.FlagZ.grLine x).B.pull j) r) ∧ GlobalTheory.GoodMetric.IsGraded E' (fun x => gr (x.1, x.2)) := by
  intro ι _ N Y j _ E' hE
  have hL (x : ι × Fin N) : ((grLine x).B.pull j).IsLB := LB.isLB_pull (grLine x).isLB j
  have hr (x : ι × Fin N) := isRatSec_colRat j x
  have hdet (τ : ι) : (genFrame j τ).det ≠ 0 := by
    show ((genMat j τ).1.transpose).det ≠ 0
    rw [Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (genMat j τ).isUnit).ne_zero
  refine ⟨fun x => divOfRatSec (hL x) (hr x), fun x => ⟨_, presents_divOfRatSec (hL x) (hr x)⟩, genFrame j, ?_, ?_⟩
  · refine (hE _ _).2 ⟨fun τ => ⟨fun a b => mem_O_ratOf.2 (regAt_genericPoint _), hdet τ,
      mem_O_ratOf.2 (regAt_genericPoint _), fun a b ha _ => absurd ha (Nat.not_lt_zero _)⟩, ?_⟩
    rw [Mat.mul_inv hdet]
    exact Par.one
  · intro y x
    have hloc : IsLocalRing (Y.X.presheaf.stalk y) := Y.X.toLocallyRingedSpace.isLocalRing y
    obtain ⟨g, hg⟩ := @exists_eq_flagPt_of_isLocalRing ι (ι × Fin (N + 1)) _ _ N Prod.fst Prod.snd
      (Y.X.presheaf.stalk y) _ hloc (Y.X.fromSpecStalk y ≫ j)
    have hb := (flagPt_eq_iff_below ι _ N Prod.fst Prod.snd Y.Fn _ _).1 (flagPt_genMat_eq j y g hg)
    have hF := isFrame_local j y g hg
    set φ : Y.X.presheaf.stalk y →+* Y.Fn := algebraMap _ _ with hφ
    set g' : ι → GL (Fin N) Y.Fn := fun τ => Matrix.GeneralLinearGroup.map φ (g τ) with hg'
    have hex (l : Fin (N + 1)) : ∃ c, IsUnit (plVec (g x.1).1 l c) := by
      by_contra h
      push_neg at h
      have hle : Ideal.span (Set.range (plVec (g x.1).1 l)) ≤ IsLocalRing.maximalIdeal _ :=
        Ideal.span_le.2 (Set.range_subset_iff.2 fun a => (IsLocalRing.mem_maximalIdeal _).2 (h _))
      rw [span_plVec] at hle
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hle)
    obtain ⟨I, hI⟩ := hex (Fin.castSucc x.2)
    obtain ⟨J, hJ⟩ := hex (Fin.succ x.2)
    have hmap (l : Fin (N + 1)) (c) : plVec (g' x.1).1 l c = φ (plVec (g x.1).1 l c) := minor_map φ _ _ _
    have hI' : plVec (g' x.1).1 _ I ≠ 0 := by rw [hmap]; exact (hI.map φ).ne_zero
    have hJ' : plVec (g' x.1).1 _ J ≠ 0 := by rw [hmap]; exact (hJ.map φ).ne_zero
    obtain ⟨hGI, hGJ, hdiag⟩ := diag_minor (genMat j x.1) (g' x.1)
      (fun a b hba => hb x.1 a b ⟨(x.1, ⟨a, Nat.lt_succ_of_lt a.isLt⟩), rfl, hba, le_refl _⟩) x.2 _ _ hI' hJ'
    have hu : UnitAt y (plVec (g' x.1).1 _ I / plVec (g' x.1).1 _ J) := by
      refine ⟨((hI.unit * hJ.unit⁻¹ : (Y.X.presheaf.stalk y)ˣ) : Y.X.presheaf.stalk y), Units.isUnit _, ?_⟩
      rw [Units.val_mul, map_mul, map_units_inv, IsUnit.unit_spec, IsUnit.unit_spec, hmap, hmap, div_eq_mul_inv]
    let a : (grLine ((x.1, x.2) : ι × Fin N)).B.ι := (fun _ => I, fun _ => J)
    have hc : y ∈ ((grLine ((x.1, x.2) : ι × Fin N)).B.pull j).U (fun _ => a) := by
      have h₁ := (le_gr_iff g (x.1, x.2) a).2 ⟨hI, hJ⟩
      rw [← hg] at h₁
      have h₂ := (le_pull_iff _ j (Y.X.fromSpecStalk y) (fun _ => a)).2 h₁
        (x := IsLocalRing.closedPoint (Y.X.presheaf.stalk y)) trivial
      have h₃ : Y.X.fromSpecStalk y (IsLocalRing.closedPoint (Y.X.presheaf.stalk y)) ∈
          ((grLine ((x.1, x.2) : ι × Fin N)).B.pull j).U (fun _ => a) := h₂
      rwa [Scheme.fromSpecStalk_closedPoint] at h₃
    have he := (presents_divOfRatSec (hL (x.1, x.2)) (hr (x.1, x.2))).isEqn _ y hc
    refine ⟨fun τ => (g' τ).1.transpose, (hE y _).2 hF,
      colRat (genMat j) (x.1, x.2) a * Units.mk0 _ (div_ne_zero hI' hJ'), ?_, ?_⟩
    · refine hdiag.trans ?_
      rw [Units.val_mul, val_colRat (genMat j) (x.1, x.2) a hGI hGJ, Units.val_mk0]
      rfl
    · refine he.iff_unitAt.2 ?_
      rw [Units.val_mul, mul_div_cancel_left₀ _ (Units.ne_zero _), Units.val_mk0]
      exact hu
end _root_.GlobalTheory.T
