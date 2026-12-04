-- Prove2me | solution 1 for GlobalTheory.NoethLiftObj.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:48:18.825622+00:00
-- url     : https://prove2.me/submissions/2caef352-5d8c-4836-9a26-bd72c2b07b99

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubringStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftOfNoetherianCase
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published
  GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NoethLiftObj
open scoped CategoryTheory.Obj
namespace GlobalTheory.NoethLiftObj
theorem _root_.solution {S S' S'' : Scheme.{0}} {G : Over S} [GrpObj G] {G'' : Over S''} [GrpObj G'']
    {f : S' ⟶ S} {k : S'' ⟶ S'} {t : S'' ⟶ S} {φ : G''.left ⟶ G.left} (h : IsGrpPullback G'' G t φ)
    (e : k ≫ f = t) {g : ℕ} (hG : IsAbelianScheme G) (hg : SmoothOfRelativeDimension g G.hom) :
    ∃ (G' : Over S') (_ : GrpObj G') (ψ : G'.left ⟶ G.left) (χ : G''.left ⟶ G'.left),
      IsGrpPullback G' G f ψ ∧ IsGrpPullback G'' G' k χ ∧ χ ≫ ψ = φ ∧ IsAbelianScheme G' ∧
        SmoothOfRelativeDimension g G'.hom := by
  subst e
  have p := isGrpPullback_pullback G f
  have e₁ := p.1.lift_fst φ (G''.hom ≫ k) (by rw [h.1.w, Category.assoc])
  exact ⟨_, inferInstance, _, _, p, p.cancel (by rw [e₁]; exact h) (p.1.lift_snd _ _ _), e₁,
    PolPull.isAbelianScheme_of_isGrpPullback hG p,
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback p.1 hg⟩
end GlobalTheory.NoethLiftObj
