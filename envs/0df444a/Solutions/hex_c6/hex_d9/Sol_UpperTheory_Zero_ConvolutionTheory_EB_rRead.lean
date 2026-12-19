-- Prove2me | solution 1 for UpperTheory.Zero.ConvolutionTheory.EB.rRead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T03:23:15.584896+00:00
-- url     : https://prove2.me/submissions/07e4460d-415f-4f85-9c10-a777476f06fb

import Definitions.hex_38.hex_86.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_CuspReadPTrue
import Definitions.hex_6c.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_ReadOne
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_ValLim
import Definitions.hex_be.hex_7c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_InfLimit
import Definitions.hex_51.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_KgFacts
import Definitions.hex_d6.hex_49.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_SatCard
import Definitions.hex_8a.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_Places
import Definitions.hex_72.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_BadFinite
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_cd.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_bad_finite
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_d7.hex_a7.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_bad_finite
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_cb.hex_5a.Thm_Formalism_MainNotions_BridgeLemma_bad_finite
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_7d.hex_ee.Thm_GlobalTheory_BrCoefFock_key
import Theorems.hex_4b.hex_b0.Thm_GlobalTheory_Chain_LiftReg_Tame_comp
import Theorems.hex_29.hex_b3.Thm_GlobalTheory_Chain_LiftReg_Tame_congr
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_CptSobProof_Van_rw
import Theorems.hex_ed.hex_8a.Thm_GlobalTheory_CompanionTheory_WaveK_Word_Pr_comp
import Theorems.hex_1a.hex_74.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveZ_Good_comp
import Theorems.hex_35.hex_2f.Thm_GlobalTheory_CompanionTheory_WaveMult_ZJoint_Pres_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_Cont_HolValueAt_div
import Theorems.hex_96.hex_21.Thm_GlobalTheory_Cont_IsExtAt_div
import Theorems.hex_ef.hex_1f.Thm_GlobalTheory_Cont_IsExtAt_eventually
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_7d.hex_08.Thm_GlobalTheory_GenericFreeness_IsBasisAway_union
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_43.hex_56.Thm_GlobalTheory_HeightCounting_Blocks_FrobFam_congr
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_60.hex_f1.Thm_GlobalTheory_HullClasses_key
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_ProjModelDim_IsHolFamily_eventually
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_RelExp_HolAt_eventually
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_8a.hex_7a.Thm_GlobalTheory_RowPar_FrobFam_congr
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_b4.hex_fa.Thm_GlobalTheory_SplitFlip_CondLE_div
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_b2.hex_c2.Thm_GlobalTheory_TypeDatumRefactor_key
import Theorems.hex_a5.hex_bb.Thm_GlobalTheory_TypeSum_IsAvg_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_f9.hex_1e.Thm_GroundTheory_Automorphic_RestrictedTensor_IsStable_union
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero
import Theorems.hex_32.hex_b5.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_injOn_8b27bc3b6990
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_36.hex_ee.Thm_P2M_GlobalTheory_ZM_RepBC_le__8683792fd0d2
import Theorems.hex_3a.hex_a5.Thm_P2M_GlobalTheory_ZM_RepBC_le__aa335c156472
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_76.hex_42.Thm_PositivityTheory_RgBcC_CxbDer_key
import Theorems.hex_14.hex_d0.Thm_PositivityTheory_Rg_BcB_CG_InfiniteConvergence_key
import Theorems.hex_b4.hex_ea.Thm_PositivityTheory_Rg_BcB_Desc_Comp_congr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f5.hex_36.Thm_UpperTheory_V_TR_CuspSub_IsLocComp_congr
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ef.hex_60.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Asm_places
import Theorems.hex_32.hex_68.Thm_UpperTheory_Zero_ConvolutionTheory_EB_infLimit
import Theorems.hex_12.hex_48.Thm_UpperTheory_Zero_ConvolutionTheory_EB_kgFacts
import Theorems.hex_75.hex_9c.Thm_UpperTheory_Zero_ConvolutionTheory_EB_readOne
import Theorems.hex_33.hex_56.Thm_UpperTheory_Zero_ConvolutionTheory_EB_satCard
import Theorems.hex_ff.hex_95.Thm_UpperTheory_Zero_ConvolutionTheory_EB_valLim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
namespace UpperTheory.Zero.ConvolutionTheory.EB
attribute [local instance] borelG borelF borelA borelH
private theorem bad_finite {E : Type} [Field E] [NumberField E] [IsCMField E] (Z : Finset (Pl E)) :
    {w : Pl E | ¬ Off Z w}.Finite := by
  obtain ⟨-, hcp, -, -⟩ := UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.places E
  have hinj : Function.Injective (cPl : Pl E → Pl E) := fun x y h => by
    rw [← (hcp x).1, ← (hcp y).1, h]
  refine (Z.finite_toSet.union (Z.finite_toSet.preimage hinj.injOn)).subset fun w hw => ?_
  by_contra hc
  exact hw ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
private theorem off_of_mem {E : Type} [Field E] [NumberField E] [IsCMField E] {S : Set (Pl E)}
    (hS : IsSection S) {Z T : Finset (Pl E)} (hZ : SplitIn S Z) (hT : ∀ w ∈ T, w ∈ S)
    (hd : Disjoint T Z) (w : Pl E) (hw : w ∈ T ∨ cPl w ∈ T) : Off Z w := by
  obtain ⟨-, hcp, -, hsec⟩ := UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.places E
  have key : ∀ u ∈ T, Off Z u := fun u hu => by
    refine ⟨Finset.disjoint_left.1 hd hu, fun hc => ?_⟩
    have e := (hsec S hS u).2 (hT u hu) (hZ _ hc).1
    rw [e] at hc
    exact Finset.disjoint_left.1 hd hu hc
  rcases hw with h | h
  · exact key w h
  · have h' := key _ h
    rw [Off, (hcp w).1] at h'
    exact ⟨h'.2, h'.1⟩
end UpperTheory.Zero.ConvolutionTheory.EB
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open UpperTheory UpperTheory.Zero UpperTheory.Zero.ConvolutionTheory UpperTheory.Zero.ConvolutionTheory.EB
attribute [local instance] borelG borelF borelA borelH
namespace UpperTheory.Zero.ConvolutionTheory.EB
theorem _root_.solution : RRead := by
  intro P hP E _ _ _ a b l₁ l₂
  obtain ⟨W₁, W₂, hW₁, hW₂, hR⟩ := readOne E a b l₁ l₂
  refine ⟨W₁, hW₁, fun D A S Z L hS hZ X hX hXc => ?_⟩
  obtain ⟨o₁, -, k₁⟩ := kgFacts E a S Z L.L₁ hS hZ (fun w => ⟨L.open₁ w, L.le₁ w⟩)
    (fun w hw => (L.off w hw).1)
  obtain ⟨o₂, -, k₂⟩ := kgFacts E b S Z L.L₂ hS hZ (fun w => ⟨L.open₂ w, L.le₂ w⟩)
    (fun w hw => (L.off w hw).2)
  have off_of : ∀ {w : Pl E}, w ∉ {w : Pl E | ¬ Off Z w} → Off Z w :=
    fun h => Classical.byContradiction fun hn => h hn
  have of_off : ∀ {w : Pl E}, Off Z w → w ∉ {w : Pl E | ¬ Off Z w} := fun h h' => h' h
  obtain ⟨J₁, hJ₁, D₁, C₁, a₁, p₁, r₁⟩ := hP E a (Kg S L.L₁) W₁ {w | ¬ Off Z w} (mW l₁) X o₁ hW₁
    (bad_finite Z) (fun w hw k hk => k₁ w (off_of hw) k hk) hX hXc
  obtain ⟨J₂, hJ₂, D₂, C₂, a₂, p₂, r₂⟩ := hP E b (Kg S L.L₂) W₂ {w | ¬ Off Z w} (mW l₂) ∅ o₂ hW₂
    (bad_finite Z) (fun w hw k hk => k₂ w (off_of hw) k hk) Set.subsingleton_empty
    (fun π h => absurd h (Set.notMem_empty π))
  refine ⟨J₁ × J₂, inferInstance, fun j => D₁ j.1, fun j => D₂ j.2, fun j => C₁ j.1, fun j => C₂ j.2,
    fun j => ⟨(a₁ j.1).1, fun w hw => ⟨(a₁ j.1).2 w (of_off hw), (a₂ j.2).2 w (of_off hw)⟩⟩,
    fun j => ⟨p₁ j.1, p₂ j.2⟩, ?_⟩
  intro T e₁ e₂ g s hT hd hSees harch hReal
  obtain ⟨sk, f, hsk, hf⟩ := hReal
  have hr := fun k => hR D A S Z L hS hZ T e₁ e₂ (sk k) (f k) hT hd (hf k).1 (hf k).2.1
  choose χa χb φ₁ φ₂ B₁ B₂ ha hb hsl n₁ u₁ t₁ c₁ n₂ u₂ t₂ c₂ hoff hv using hr
  obtain ⟨h0, ca, cb⟩ := infLimit E a b l₁ l₂ D A S Z L T e₁ e₂ s sk χa χb harch hsk ha hb
  obtain ⟨j₁, s₁, hs₁, q₁⟩ := r₁ φ₁ (fun k => mOf (χa k)) B₁
    (fun k => ⟨n₁ k, u₁ k, t₁ k, c₁ k, fun w hw => (hoff k w (off_of hw)).2.2.1, fun π hπ ψ hψ z => by
      obtain ⟨i, m₂, hi⟩ := hsl k
      exact hSees (f k) (hf k).2.2 i m₂ (φ₁ k) hi (n₁ k) (t₁ k) π hπ ψ hψ z⟩) ca
  obtain ⟨j₂, s₂, hs₂, q₂⟩ := r₂ (fun k => φ₂ (s₁ k)) (fun k => mOf (χb (s₁ k))) (fun k => B₂ (s₁ k))
    (fun k => ⟨n₂ _, u₂ _, t₂ _, c₂ _, fun w hw => (hoff _ w (off_of hw)).2.2.2,
      fun π hπ => absurd hπ (Set.notMem_empty π)⟩)
    (fun τ ε hε => hs₁.tendsto_atTop.eventually (cb τ ε hε))
  refine ⟨(j₁, j₂), ?_⟩
  have hut : Tendsto (fun k => s₁ (s₂ k)) atTop atTop := (hs₁.comp hs₂).tendsto_atTop
  have lim₁ : Tendsto (fun k => val T e₁ e₂ (B₁ (s₁ (s₂ k))) (B₂ (s₁ (s₂ k)))) atTop
      (𝓝 (val T e₁ e₂ (C₁ j₁) (C₂ j₂))) := by
    refine valLim E a b T e₁ e₂ _ _ _ _ fun w hw => ?_
    have hw' : Off Z w := off_of_mem hS hZ hT.1 hd w hw
    exact ⟨satCard E a (D₁ j₁) w _ ((a₁ j₁).2 w (of_off hw')),
      satCard E b (D₂ j₂) w _ ((a₂ j₂).2 w (of_off hw')),
      fun k => ⟨(hoff _ w hw').1, (hoff _ w hw').2.1⟩,
      fun i => (q₁ w (of_off hw') i).comp hs₂.tendsto_atTop,
      fun i => q₂ w (of_off hw') i⟩
  have hne : s (.inl ()) ≠ 0 := by rw [h0]; exact one_ne_zero
  have lim₂ := ((hsk (.inr (.inr (.inr ())))).div (hsk (.inl ())) hne).comp hut
  rw [h0, div_one] at lim₂
  exact tendsto_nhds_unique (lim₂.congr fun k => hv _) lim₁
end UpperTheory.Zero.ConvolutionTheory.EB
