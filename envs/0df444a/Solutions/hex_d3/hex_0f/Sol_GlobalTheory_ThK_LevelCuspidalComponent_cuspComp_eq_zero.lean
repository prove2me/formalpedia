-- Prove2me | solution 1 for GlobalTheory.ThK.LevelCuspidalComponent.cuspComp_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T05:22:18.537534+00:00
-- url     : https://prove2.me/submissions/0687b9e6-9851-47c3-aaba-848f6b0e104d

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Definitions.hex_0d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneFormHermitianStatement
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDiffsHermitianTwistStatement
import Definitions.hex_56.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedPlaneTowerLimit
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_84.hex_ed.Thm_GlobalTheory_CharPair_SDown_key
import Theorems.hex_d6.hex_79.Thm_GlobalTheory_CuspBlockLeft_sigma_sigma
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_c4.hex_82.Thm_GlobalTheory_FinTrig_lev_zero
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_c7.hex_0c.Thm_GlobalTheory_FlagLeviProj_key
import Theorems.hex_cb.hex_3e.Thm_GlobalTheory_FrameTorus_sigma_sigma
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InertSphericalIndices_HasResC_zero
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NonFieldTypeVanishingAlt_NonFieldTypeVanishing_zero
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e6.hex_03.Thm_GlobalTheory_LeviBlockCentre_sigma_sigma
import Theorems.hex_ce.hex_3c.Thm_GlobalTheory_LeviHC_IsLineOf_skew
import Theorems.hex_18.hex_0b.Thm_GlobalTheory_LeviIdeleHom_sigma_sigma
import Theorems.hex_95.hex_10.Thm_GlobalTheory_LieIwasawa_orth
import Theorems.hex_f4.hex_df.Thm_GlobalTheory_Mem_Lift_DCalc_skew
import Theorems.hex_05.hex_85.Thm_GlobalTheory_OneRep_Repr_zero
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e6.hex_69.Thm_GlobalTheory_T_hyperbolic_plane_form_hermitian
import Theorems.hex_d9.hex_5c.Thm_GlobalTheory_T_matched_diffs_hermitian_twist
import Theorems.hex_86.hex_65.Thm_GlobalTheory_ThK_DescB_NextStep_skew_sp
import Theorems.hex_ab.hex_00.Thm_GlobalTheory_ThK_DescB_Nondeg_diffs_reg
import Theorems.hex_6f.hex_1e.Thm_GlobalTheory_ThK_DescB_Nondeg_lev_reg
import Theorems.hex_b8.hex_66.Thm_GlobalTheory_ThK_DescB_PrimeSplit_skew_sp
import Theorems.hex_b9.hex_f8.Thm_GlobalTheory_ThK_DescB_lev_succ
import Theorems.hex_56.hex_ce.Thm_GlobalTheory_ThK_DescB_lev_zero
import Theorems.hex_3f.hex_3f.Thm_GlobalTheory_ThK_GLTwo_IsHypPlane_skew
import Theorems.hex_e8.hex_71.Thm_GlobalTheory_ThK_UnipDom_Inverse_sigma_sigma
import Theorems.hex_2d.hex_17.Thm_GlobalTheory_ThK_UnipDom_PlaneMat_sigma_sigma
import Theorems.hex_8d.hex_bc.Thm_GlobalTheory_ThK_UnipDom_PlaneRatC_sigma_sigma
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key
import Theorems.hex_9d.hex_1a.Thm_GlobalTheory_UAut_IsCentral_zero
import Theorems.hex_06.hex_8b.Thm_GlobalTheory_UnipCocptForm_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_90.hex_37.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_triple
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LevelCuspidalComponent
namespace GlobalTheory.ThK.LevelCuspidalComponent
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'),
    IsMatched B G X om om' R Rf → 1 ≤ G.q →
    ∀ (d₁ : ℕ) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ) (sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j))
      (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))), H'.IsAdapted σ B G.W (sp 0) i₀ i₁ →
      (∀ i < G.p, IsIsoPlane σ B (pl i) (sp i) (sp (i + 1))) → ∀ c : ℂ,
      BetaZero (sp 0) H' X.α X.β ((a' : ℝ) / 2) ((a : ℝ) / 2) (Diffs B G X om om' R Rf c) →
      (∀ j < G.p, BetaZero (sp (j + 1)) (pl j) X.α X.β ((a' : ℝ) / 2) (zb a j) (Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) j)) →
      ∀ i < G.p, ∀ f ∈ Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) i,
      ∀ c₀ : E, c₀ ≠ 0 → IsHermND σ (c₀ • (sp i).J.map σ) → ∀ φ' : GAd σ (c₀ • (sp i).J.map σ) → ℂ,
        (∀ (g : UA σ (sp i).J) (g' : GAd σ (c₀ • (sp i).J.map σ)), g.1 = g'.1 → φ' g' = f g) →
        ∀ K : Subgroup (GAd σ (c₀ • (sp i).J.map σ)), GlobalTheory.UAut.IsMaxCpt σ (c₀ • (sp i).J.map σ) K → GlobalTheory.UAut.IsAut σ (c₀ • (sp i).J.map σ) K φ' →
        ∀ (r : ℕ) (Xf Yf : Matrix (Fin (d₁ - 2 * i)) (Fin r) E), GlobalTheory.SiegelSet.IsWittFrame σ (c₀ • (sp i).J.map σ) Xf Yf →
          ∀ S : Finset (Fin r), ¬ (∀ k ∈ S, ∀ l ≤ k, l ∈ S) → GlobalTheory.StdPar.IsCuspComp σ (c₀ • (sp i).J.map σ) Xf Yf S K φ' 0 := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM hq d₁ H' i₀ i₁ sp pl hH hiso c h0 hj i hi f hf c₀ hc₀ hJ' φ' hφ' K hK _ r Xf Yf hW S hS
  have hT := hM.triple
  have hcm : IsCMExt F E σ := hT.base.cm
  have hσ : ∀ x, σ (σ x) = x := GlobalTheory.SiegelSet.sigma_sigma hcm
  have hsk := GlobalTheory.ThK.DescB.NextStep.skew_sp hσ B hT.geo.hW.skew hH hiso
  have key : ∀ j, j < G.p → ∀ f ∈ Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) j, ∀ c₀ : E, c₀ ≠ 0 →
      IsHermND σ (c₀ • (sp j).J.map σ) → ∀ φ' : GAd σ (c₀ • (sp j).J.map σ) → ℂ,
      (∀ (g : UA σ (sp j).J) (g' : GAd σ (c₀ • (sp j).J.map σ)), g.1 = g'.1 → φ' g' = f g) →
      ∀ K : Subgroup (GAd σ (c₀ • (sp j).J.map σ)), GlobalTheory.UAut.IsMaxCpt σ (c₀ • (sp j).J.map σ) K →
      ∀ (r : ℕ) (Xf Yf : Matrix (Fin (d₁ - 2 * j)) (Fin r) E), GlobalTheory.SiegelSet.IsWittFrame σ (c₀ • (sp j).J.map σ) Xf Yf →
        ∀ S : Finset (Fin r), ¬ (∀ k ∈ S, ∀ l ≤ k, l ∈ S) → GlobalTheory.StdPar.IsCuspComp σ (c₀ • (sp j).J.map σ) Xf Yf S K φ' 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [lev_zero]
      exact GlobalTheory.T.hyperbolic_plane_form_hermitian hKP F E σ hcm (a + a') d₁ G.W (sp 0) H' hT.geo.hW.skew hH.rank hH.xx hH.yy hH.xy hH.orth hH.gram
        _ _ _ _ _ _ h0 (GlobalTheory.ThK.DescB.Nondeg.diffs_reg hKP hM c) (GlobalTheory.T.matched_diffs_hermitian_twist hKP F E σ B a a' G X om om' R Rf hM c)
    | succ j ih =>
      intro hp
      rw [lev_succ]
      have hI := hiso j (by omega)
      exact GlobalTheory.T.hyperbolic_plane_form_hermitian hKP F E σ hcm _ _ (sp j) (sp (j + 1)) (pl j) (hsk j (by omega)) hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
        hI.2.2.2.2.1 hI.2.2.2.2.2.1 _ _ _ _ _ _ (hj j (by omega))
        (GlobalTheory.ThK.DescB.Nondeg.lev_reg hKP hM hH hiso c h0 hj j (by omega)) (ih (by omega))
  exact key i hi f hf c₀ hc₀ hJ' φ' hφ' K hK r Xf Yf hW S hS
end GlobalTheory.ThK.LevelCuspidalComponent
