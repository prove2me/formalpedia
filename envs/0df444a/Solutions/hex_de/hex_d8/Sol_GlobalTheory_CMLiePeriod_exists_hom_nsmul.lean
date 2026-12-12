-- Prove2me | solution 1 for GlobalTheory.CMLiePeriod.exists_hom_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:42:31.310673+00:00
-- url     : https://prove2.me/submissions/160076d7-b3eb-4350-9e14-c7f9cd7c35bd

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_f4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneOfSurjective
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivDescendsToNumberField
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultiplierIffExistsHom
import Definitions.hex_72.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLattice
import Definitions.hex_aa.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealNormPowSixMulDiscriminantClassInv
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_fa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemeLieBasisInvariants
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurvesOfWeierstrassCurves
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_80.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodRatioAlgebraic
import Theorems.hex_c3.hex_bb.Thm_GlobalTheory_CMLiePeriod_exists_lifts_nsmul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_e9.hex_13.Thm_GlobalTheory_LatticeHom_exists_complementary_theta
import Theorems.hex_94.hex_15.Thm_GlobalTheory_LatticeHom_exists_isMonHom_of_complementary
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_2a.hex_ca.Thm_GlobalTheory_ThetaLarge_exists_theta_apply_ne_zero
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CMLiePeriod
namespace GlobalTheory.CMLiePeriod
theorem _root_.solution (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (hA : IsAbelianScheme A)
    (hgA : SmoothOfRelativeDimension g A.hom) (L : LB A.left) (u : HolUnif A L g) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (P : Out.PolAV (Sp ℂ)) (w : HolUnif P.A P.L P.g) (Hm : Matrix (Fin P.g) (Fin P.g) ℂ) (χ : w.Λ → ℂ),
      w.IsAH Hm χ → (∀ (k : ℕ) θ, w.IsThetaFn Hm χ k θ → ∃ s, w.IsFnPow k s θ) →
      ∀ F : (Fin P.g → ℂ) →ₗ[ℂ] (Fin g → ℂ), (∀ l ∈ w.Λ, F l ∈ u.Λ) →
        ∃ f : P.A ⟶ A, IsMonHom f ∧ ∀ z, u.ex (((m : ℂ) • F) z) = w.ex z ≫ f := by
  obtain ⟨hL, -⟩ := abelianSchemeLaws_all
  obtain ⟨Q, v, Hm', χ', q, J, m, hAH', hfn, hq, hm, hJΛ, hJ⟩ := exists_lifts_nsmul A g hA hgA L u
  refine ⟨m, hm, fun P w Hm χ hAH hsec F hF => ?_⟩
  have hΛ : ∀ l ∈ w.Λ, (J ∘ₗ F) l ∈ v.Λ := fun l hl => hJΛ _ (hF l hl)
  obtain ⟨d, hd⟩ := LatticeHom.exists_complementary_theta ThetaLarge.exists_theta_apply_ne_zero w v P.isLB Q.isLB hAH hAH'
    (J ∘ₗ F) hΛ 4
  obtain ⟨f, hf, hfe⟩ := LatticeHom.exists_isMonHom_of_complementary hL.ample P Q w v hsec hfn (J ∘ₗ F) hΛ d hd
  refine ⟨f ≫ q, inferInstance, fun z => ?_⟩
  rw [← Category.assoc, ← hfe, LinearMap.comp_apply, hJ, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
end GlobalTheory.CMLiePeriod
