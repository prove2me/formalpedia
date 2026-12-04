-- Prove2me | solution 1 for PositivityTheory.Xgn.DegreeMultiplicationNorm.finrank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:46:59.698221+00:00
-- url     : https://prove2.me/submissions/76d52c60-4f07-4bb2-8402-94aa4c459f5e

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHighTwistSectionNeZeroStatement
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_95.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPositiveDefiniteQuadraticFormEndomorphisms
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DegreeMultiplicationNorm
import Theorems.hex_67.hex_d9.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_sandwich
import Theorems.hex_f5.hex_76.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_cls_pw
import Theorems.hex_04.hex_46.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_exists_injective
import Theorems.hex_cb.hex_f0.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_Eff_nsmul
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_93.hex_e9.Thm_GlobalTheory_VeryAmpleGrowth_finite_monotone_growth
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.DegreeMultiplicationNorm
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU
open GlobalTheory.FiniteCover GlobalTheory.CechPic
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {X : Scheme.{0}}
namespace PositivityTheory.Xgn.DegreeMultiplicationNorm
theorem _root_.solution {K : Type} [Field K] [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of K)) {g : ℕ}
    (hg : SmoothOfRelativeDimension g f) {H : LB X} (hH : H.IsLB) {m : ℕ} {s : Fin (m + 1) → LB.Sec H}
    (hs : VeryAmpleBy f H s) : ∃ C : ℕ, ∀ (φ : X ⟶ X) [IsFinite φ] [Flat φ] [Surjective φ], φ ≫ f = f →
      ∀ d : ℕ, (∀ x, φ.finrank x = d) → ∀ M : ℕ, 1 ≤ M → Eff (M • cls H hH - pull φ (cls H hH)) →
        d ≤ C * M ^ g := by
  obtain ⟨hfin, -, c, C, -, hgrow⟩ := GlobalTheory.VeryAmpleGrowth.finite_monotone_growth K X f g hg H m s hH hs
  refine ⟨c * C * 2 ^ g, fun φ _ _ _ hφ d hd M hM he => ?_⟩
  have inj : ∀ t : ℕ, ∃ F : SecOnR (φ ≫ f) ((AbLaw.pw H t).pull φ) ⊤ →ₗ[K]
      SecOnR f (AbLaw.pw H ((M * t : ℕ) : ℤ)) ⊤, Function.Injective F := by
    intro t
    obtain ⟨F, hF⟩ := exists_injective (pull_isLB (isLB_pw hH t) φ) (isLB_pw hH ((M * t : ℕ) : ℤ)) (by
      rw [cls_pull (isLB_pw hH t), cls_pw hH, cls_pw hH, natCast_zsmul, natCast_zsmul, map_nsmul, mul_comm,
        mul_smul, ← smul_sub]
      exact he.nsmul t)
    rw [hφ]
    exact ⟨SecOnR.lin f F, hF⟩
  obtain ⟨a, ha⟩ := sandwich K X X f φ H m s hH hs d hd hfin fun t => by
    obtain ⟨F, hF⟩ := inj t
    haveI := hfin (M * t)
    exact Module.Finite.of_injective F hF
  obtain ⟨F, hF⟩ := inj (a + 1 + a)
  haveI := hfin (M * (a + 1 + a))
  have h1 := (ha (a + 1)).1.trans (LinearMap.finrank_le_finrank_of_injective hF)
  have h2 := (hgrow (a + 1) (by omega)).1
  have h3 := (hgrow (M * (a + 1 + a)) (Nat.mul_pos hM (by omega))).2
  have h4 : (M * (a + 1 + a)) ^ g ≤ (M * (2 * (a + 1))) ^ g :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (show 0 < a + 1 by omega) g)
  calc d * (a + 1) ^ g ≤ d * (c * _) := Nat.mul_le_mul_left _ h2
    _ = c * (d * _) := by ring
    _ ≤ c * (C * (M * (2 * (a + 1))) ^ g) :=
      Nat.mul_le_mul_left _ (h1.trans (h3.trans (Nat.mul_le_mul_left _ h4)))
    _ = _ := by rw [mul_pow, mul_pow]; ring
end PositivityTheory.Xgn.DegreeMultiplicationNorm
