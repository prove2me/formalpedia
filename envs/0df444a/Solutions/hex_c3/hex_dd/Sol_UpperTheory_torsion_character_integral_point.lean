-- Prove2me | solution 1 for UpperTheory.torsion_character_integral_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T01:39:57.529713+00:00
-- url     : https://prove2.me/submissions/38180ee4-fa03-47c8-b25e-2836233950d5

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_36.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionCharsStatement
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointExtensionSplitStatement
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_e7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfPowEqOne
import Definitions.hex_50.hex_ef.Def_Development_AutomorphicArithmetic_DivisorFrames_TorsionCharacterIntegralPoint
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9c.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndBCNab_hid
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_ArcPull_IsArcBase_ne_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CoverNorm_Norms_congr
import Theorems.hex_f5.hex_1c.Thm_GlobalTheory_DRFlag_IntStep_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FactorDepth_isTanAtG_map
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_a9.hex_03.Thm_GlobalTheory_FibreEmbed_sp_id
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_0b.hex_0a.Thm_GlobalTheory_FlagEmb_comb_unique
import Theorems.hex_d8.hex_6b.Thm_GlobalTheory_FlagEmb_exists_comb
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_GenericSectionBasis_exists_comb
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_e9.hex_57.Thm_GlobalTheory_GermJets_exists_comb
import Theorems.hex_23.hex_6a.Thm_GlobalTheory_GrCl_IntPt_unimod
import Theorems.hex_56.hex_80.Thm_GlobalTheory_GrCl_RowCombination_exists_comb
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_8a.hex_e3.Thm_GlobalTheory_HTLevel_dlog_down
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_47.hex_7f.Thm_GlobalTheory_HtGen_splitK_of_isAlgClosed
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_8d.hex_3d.Thm_GlobalTheory_IntAdeleComplete_exists_comb
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_4d.hex_21.Thm_GlobalTheory_KS_EndClass_comb_unique
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_98.hex_a9.Thm_GlobalTheory_KaUnique_comb_unique
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_81.hex_fd.Thm_GlobalTheory_LatDRFree_intO_isLocalRing
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_46.hex_e2.Thm_GlobalTheory_LineNorm_WedgeMax_comb_unique
import Theorems.hex_7a.hex_e7.Thm_GlobalTheory_LineNorm_WedgeMax_exists_comb
import Theorems.hex_eb.hex_37.Thm_GlobalTheory_LocM_At_FlP_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_19.hex_ef.Thm_GlobalTheory_LocM_FJ_GrTriv_IsVal_change
import Theorems.hex_5e.hex_e1.Thm_GlobalTheory_LocM_IsFrame_exists_comb
import Theorems.hex_ce.hex_70.Thm_GlobalTheory_LocM_MapComp_comb_unique
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_ca.hex_12.Thm_GlobalTheory_LocM_Per_Rel_congr
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_fa.hex_16.Thm_GlobalTheory_LocM_StepFrame_Adapted_res
import Theorems.hex_97.hex_58.Thm_GlobalTheory_LocM_StepFrame_Bas_congr
import Theorems.hex_2c.hex_fb.Thm_GlobalTheory_LocM_Thg_Sec_IsBasis_ne_zero
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_1a.hex_8c.Thm_GlobalTheory_Reg_ReframeEx_comb_unique
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_c8.hex_f3.Thm_GlobalTheory_Reg_VecComb_comb_unique
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_aa.hex_4d.Thm_GlobalTheory_RigidGeneric_exists_comb
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_9c.hex_41.Thm_GlobalTheory_SaturatedSections_exists_comb
import Theorems.hex_84.hex_33.Thm_GlobalTheory_SecLimit_exists_comb
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_30.hex_cd.Thm_GlobalTheory_SegreCoord_exists_comb
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_b2.hex_00.Thm_GlobalTheory_SeriesValue_ValAt_succ
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_b0.hex_a9.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_one
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_54.hex_9e.Thm_GlobalTheory_T_integral_point_extension_split
import Theorems.hex_43.hex_a1.Thm_GlobalTheory_T_tangent_basis_torsion_chars
import Theorems.hex_98.hex_b0.Thm_GlobalTheory_T_torsionChar_extends_divisible_level
import Theorems.hex_15.hex_38.Thm_GlobalTheory_TanBasisLocal_comb_unique
import Theorems.hex_06.hex_82.Thm_GlobalTheory_TermSize_exists_comb
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_5d.hex_e5.Thm_GlobalTheory_ThetaCoset_exists_label
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_9d.hex_05.Thm_GlobalTheory_ThetaToObj_exists_comb
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_dc.hex_8c.Thm_GlobalTheory_TorsCharExt_intO_isFractionRing
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_TorsCharExt_intO_valuationRing
import Theorems.hex_a1.hex_e1.Thm_GlobalTheory_TorsCharExt_sp_id
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_ee.hex_66.Thm_GlobalTheory_TrivFlag_NormsAt_congr
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_TwistBC_exists_comb
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_2b.hex_af.Thm_GlobalTheory_UU_ExpTotal_exists_comb
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_19.hex_be.Thm_GlobalTheory_UU_SchurComp_exists_comb
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_74.hex_7e.Thm_GlobalTheory_WeilTorsChar_exists_mulEquiv_points
import Theorems.hex_df.hex_e9.Thm_GlobalTheory_ZH_AbPol_exists_comb
import Theorems.hex_a1.hex_85.Thm_GlobalTheory_ZH_AdaptedSpan_exists_comb
import Theorems.hex_02.hex_05.Thm_GlobalTheory_ZH_LinkMatrix_exists_comb
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_1b.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_label
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_f6.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_cons
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_9a.hex_b9.Thm_ReciprocityTheory_PGsh_FP_ext
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame
private theorem exists_int_lift {L K : Type} [AddCommGroup L] [Module.Projective ℤ L] [Field K] {q : ℕ} (hq : q ≠ 0)
    {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ q) (g : L → Kˣ) (hg : ∀ a b, g (a + b) = g a * g b) (hgq : ∀ a, g a ^ q = 1) :
    ∃ f : L →ₗ[ℤ] ℤ, ∀ b, g b = ζ ^ f b := by
  haveI : NeZero q := ⟨hq⟩
  have hm : ∀ a, g a ∈ Subgroup.zpowers ζ := fun a => by
    rw [hζ.zpowers_eq]
    exact (mem_rootsOfUnity _ _).2 (hgq a)
  let G : L →+ Additive (Subgroup.zpowers ζ) :=
    AddMonoidHom.mk' (fun a => Additive.ofMul ⟨g a, hm a⟩) fun a b => congrArg Additive.ofMul (Subtype.ext (hg a b))
  let π : ℤ →+ Additive (Subgroup.zpowers ζ) :=
    AddMonoidHom.mk' (fun k => Additive.ofMul ⟨ζ ^ k, k, rfl⟩) fun a b =>
      congrArg Additive.ofMul (Subtype.ext (zpow_add ζ a b))
  obtain ⟨f, hf⟩ := Module.projective_lifting_property π.toIntLinearMap G.toIntLinearMap (by
    rintro ⟨_, k, rfl⟩
    exact ⟨k, rfl⟩)
  exact ⟨f, fun b => (congrArg (fun z => (z.toMul : Kˣ)) (LinearMap.congr_fun hf b)).symm⟩
private theorem exists_label {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
    (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) {R K : Type} [CommRing R] [Field K] {io : R →+* K}
    (hio : Function.Injective io) {x : Sp R ⟶ Z.X} {y : Sp K ⟶ Xo.XF c} {q : ℕ} (hq : q ≠ 0)
    {ch : Dw.La → TorsChar Z.t x q} (hW : WeilLab Z io x y q ch) (χ : GlobalTheory.HtGen.TorsK Z.t (y ≫ Z.j) q →* Kˣ) :
    ∃ a, GlobalTheory.HtGen.InducedBy χ x io (RingHom.id R) (ch a) := by
  obtain ⟨lb, ζ, ⟨hζ, hadd, -, hsur, -⟩, hch⟩ := hW
  obtain ⟨Φ, hΦ⟩ := GlobalTheory.WeilTorsChar.exists_mulEquiv_points _ _ _ _ Z.m.cart (Over.mk y)
  let Ψ : (Over.mk y ⟶ Z.oF.t.G) ≃* (Over.mk (y ≫ Z.j) ⟶ Z.t.G) := Φ
  have hΨ : ∀ s, (Ψ s).left = s.left ≫ Z.m.φ := hΦ
  have ht : ∀ b, Ψ (lb b) ∈ GlobalTheory.HtGen.TorsK Z.t (y ≫ Z.j) q := fun b => by
    change Ψ (lb b) ^ q = 1
    rw [← map_pow, (hsur _).2 ⟨b, rfl⟩, map_one]
  haveI : Module.Projective ℤ Dw.La := by
    obtain ⟨s, hs⟩ := Module.projective_def'.1 Dw.proj
    exact Module.Projective.of_split (s.restrictScalars ℤ)
      ((Finsupp.linearCombination (𝓞 E) (id : Dw.La → Dw.La)).restrictScalars ℤ)
      (LinearMap.ext fun a => LinearMap.congr_fun hs a)
  obtain ⟨f, hf⟩ := exists_int_lift hq hζ (fun b => χ ⟨Ψ (lb b), ht b⟩) (fun a b => by
    rw [← map_mul]
    congr 1
    exact Subtype.ext ((congrArg Ψ (hadd a b)).trans (map_mul Ψ _ _))) (fun b => by
    rw [← map_pow, show (⟨Ψ (lb b), ht b⟩ : GlobalTheory.HtGen.TorsK Z.t (y ≫ Z.j) q) ^ q = 1 from Subtype.ext (ht b), map_one])
  obtain ⟨a, ha⟩ := Dw.unimod.2 f
  refine ⟨a, fun σ k r w hσ hk hw hr => ?_⟩
  have hk1 : Ψ.symm k.1 ^ q = 1 := by
    rw [← map_pow, show k.1 ^ q = 1 from k.2, map_one]
  obtain ⟨b, hb⟩ := (hsur _).1 hk1
  have hb' : Ψ (lb b) = k.1 := by rw [hb, MulEquiv.apply_symm_apply]
  have hid : spMap (RingHom.id R) = 𝟙 _ := GlobalTheory.TorsCharExt.sp_id R
  have hx : spMap (RingHom.id R) ≫ x = spMap (algebraMap R R) ≫ x := rfl
  have hw1 : w ^ q = 1 := by
    have : w = GlobalTheory.TorsCharExt.pull Z.t (spMap (RingHom.id R)) hx.symm σ := Over.OverMorphism.ext hw
    rw [this, ← map_pow, hσ, map_one]
  have h1 := hch a b w hw1 (by rw [← hΨ, hb', hk, hw, hid, Category.id_comp])
  apply hio
  rw [h1, RingHom.id_apply, hr, ha, ← hf b]
  congr 2
  exact Subtype.ext hb'
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame
namespace UpperTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)) [IsLocallyNoetherian Z.X], Z.X.IsSeparated → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : Sp ↥(intO ℂ_[p]) ⟶ Z.X) (y : Sp ℂ_[p] ⟶ Xo.XF c), 2 ≤ n → spMap (intO ℂ_[p]).subtype ≫ x = y ≫ Z.j → ∀ ch : Dw.La → TorsChar Z.t x (p ^ n), WeilLab Z (intO ℂ_[p]).subtype x y (p ^ n) ch → ∀ (g : ℕ) (e : Fin g → (Sp (DualNumber ↥(intO ℂ_[p])) ⟶ Z.t.G.left)) (h : Dw.La → Fin g → ↥(intO ℂ_[p])), IsTanBasis Z.t x e → (∀ a, DlogIs Z.t p n (ch a) e (h a)) → ∀ cf : Fin g → ℂ_[p], (cf ∈ latCo Z.t p (spMap (intO ℂ_[p]).subtype ≫ x) (fun i => spMap (dualMap (intO ℂ_[p]).subtype) ≫ e i) ↔ ∀ a, ‖∑ i, (h a i : ℂ_[p]) * cf i‖ ≤ 1) ∧ (cf ∈ latCo Z.t p (spMap (intO ℂ_[p]).subtype ≫ x) (fun i => spMap (dualMap (intO ℂ_[p]).subtype) ≫ e i) → ∀ i, ‖(p : ℂ_[p]) * cf i‖ ≤ 1) := by
  intro E _ _ _ H Dw l Xo c Z _ hX p hp n x y hn hxy ch hW g e h he hD cf
  classical
  have hq : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hd : p ^ 2 ∣ p ^ n := pow_dvd_pow p hn
  haveI := GlobalTheory.LatDRFree.intO_isLocalRing ℂ_[p]
  haveI := GlobalTheory.TorsCharExt.intO_valuationRing ℂ_[p]
  haveI := GlobalTheory.TorsCharExt.intO_isFractionRing ℂ_[p]
  haveI : IsIntegrallyClosed ↥(intO ℂ_[p]) := inferInstanceAs (IsIntegrallyClosed ↥(GlobalTheory.TorsCharExt.intV ℂ_[p]))
  have hζ : ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ n) := by
    obtain ⟨lb, ζ, ⟨hζ, -⟩, -⟩ := hW
    exact ⟨ζ, IsPrimitiveRoot.coe_units_iff.2 hζ⟩
  obtain ⟨hfin, hind⟩ := GlobalTheory.T.integral_point_extension_split E H Z.X Z.t ℂ_[p] (y ≫ Z.j) (p ^ n) hq hζ
    (GlobalTheory.HtGen.splitK_of_isAlgClosed Z.t _ hq) ↥(intO ℂ_[p]) x hxy
  obtain ⟨-, hex, hag⟩ := hind p (RingHom.id _) x inferInstance (by rw [GlobalTheory.TorsCharExt.sp_id, Category.id_comp])
  choose lab hlab using exists_label Z (intO ℂ_[p]).subtype_injective hq hW
  obtain ⟨N, ⟨eqv⟩⟩ := Finite.exists_equiv_fin (GlobalTheory.HtGen.TorsK Z.t (y ≫ Z.j) (p ^ n) →* ℂ_[p]ˣ)
  have heC := fun i => GlobalTheory.FactorDepth.isTanAtG_map Z.t (intO ℂ_[p]).subtype (he.1 i)
  obtain ⟨w, -, hw⟩ := Guard.exists_comb heC cf
  have hmem : cf ∈ latCo Z.t p (spMap (intO ℂ_[p]).subtype ≫ x) (fun i => spMap (dualMap (intO ℂ_[p]).subtype) ≫ e i) ↔
      w ∈ latHT Z.t p (spMap (intO ℂ_[p]).subtype ≫ x) :=
    ⟨fun ⟨w', h1, h2⟩ => Guard.comb_unique heC h2 hw ▸ h1, fun h1 => ⟨w, h1, hw⟩⟩
  have key := fun a₀ : Dw.La =>
    GlobalTheory.T.tangent_basis_torsion_chars E H Z.X Z.t hX p x g e he (N + 1)
      (fun j => GlobalTheory.HTLevel.res hd (ch (Fin.cons (α := fun _ => Dw.La) a₀ (fun k => lab (eqv.symm k)) j)))
      (fun j => h (Fin.cons (α := fun _ => Dw.La) a₀ (fun k => lab (eqv.symm k)) j))
      (fun c' => by
        obtain ⟨c'', hc''⟩ := GlobalTheory.T.torsionChar_extends_divisible_level E H Z.X Z.t ℂ_[p] x (p ^ 2) (p ^ n) hq hd c'
        obtain ⟨χ, hχ⟩ := hex c''
        refine ⟨(eqv χ).succ, fun B _ _ _ v hv => ?_⟩
        have hv' : v ^ (p ^ n) = 1 := by
          obtain ⟨k, hk⟩ := hd
          rw [hk, pow_mul, hv, one_pow]
        rw [← hc'' B v hv, hag χ c'' _ hχ (hlab χ) B v hv', Fin.cons_succ, Equiv.symm_apply_apply]
        rfl)
      (fun j => GlobalTheory.HTLevel.dlog_down hn _ _ (fun _ _ _ _ _ _ => rfl) he.1 (hD _)) cf w hw
  rw [hmem]
  exact ⟨⟨fun hL a => (key a).1.1 hL 0, fun hA => (key 0).1.2 fun j => hA _⟩, (key 0).2⟩
end UpperTheory
