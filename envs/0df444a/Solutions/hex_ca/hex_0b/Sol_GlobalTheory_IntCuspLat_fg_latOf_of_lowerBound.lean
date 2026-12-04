-- Prove2me | solution 1 for GlobalTheory.IntCuspLat.fg_latOf_of_lowerBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:18:03.274778+00:00
-- url     : https://prove2.me/submissions/0be53a12-d5bf-4749-a0a9-85b5f8add8f6

import Mathlib
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_9f.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_CmFrameOfEq
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_08.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_TBDisc
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_84.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRankOneCuspLatticeDataOfPrincipal
import Definitions.hex_aa.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsKroneckerCmLogPeriodEqConst
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsIntegralLevelMulKappa
import Definitions.hex_47.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SumExtendByZeroLeSum
import Definitions.hex_af.hex_77.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConstantCmEvaluationFitsRoom
import Definitions.hex_5e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundCmFrameNonvanishing
import Definitions.hex_1d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GamAtOfLawsJ
import Definitions.hex_80.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgLatOfOfLowerBound
import Theorems.hex_ff.hex_08.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_add
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_19.hex_e6.Thm_GlobalTheory_HasQExpansion_eq_zero
import Theorems.hex_55.hex_2e.Thm_GlobalTheory_HermTensorKernel_LocZero_add
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_L2SquaredNorms_IsL2SquareIntegralProblem_nonneg
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_62.hex_af.Thm_GlobalTheory_PsiCompare_LevelOneEq_eq_zero
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_6b.hex_9b.Thm_discriminant_of_product_lower
import Theorems.hex_43.hex_b3.Thm_formalGroup_of_discriminant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.RunIn
open GlobalTheory GlobalTheory.IntCuspLat
namespace GlobalTheory.IntCuspLat
theorem _root_.solution {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra K R]
    [Algebra (𝓞 K) R] [IsScalarTower (𝓞 K) K R] (C : Submodule K R) [FiniteDimensional K C]
    (Vs : HeightOneSpectrum (𝓞 K) → Set (R → EReal)) (hV : ∀ la, ∀ v ∈ Vs la, IsVal la v)
    (N : (K →+* ℂ) → R → ℝ) (hN : ∀ σ, IsNormOn C σ (N σ)) (B : ℝ)
    (hB : ∀ F ∈ C, (∀ la, ∀ v ∈ Vs la, 0 ≤ v F) → F ≠ 0 → -B ≤ ∑ σ : K →+* ℂ, Real.log (N σ F)) :
    (latOf C Vs hV).FG := by
  let Nf : TB.NormFam K C :=
    { N := fun σ F => N σ F
      nonneg := fun σ F => (hN σ).nonneg _ F.2
      eq_zero := fun σ F h0 => Subtype.ext ((hN σ).defin _ F.2 h0)
      smul := fun σ a F => (hN σ).smul a _ F.2
      add := fun σ F G => (hN σ).add _ F.2 _ G.2 }
  exact formalGroup_of_discriminant _ _ Nf _ (discriminant_of_product_lower _ _ Nf _ B fun F hF h0 =>
    hB F.1 F.2 hF fun h1 => h0 (Subtype.ext h1))
end GlobalTheory.IntCuspLat
