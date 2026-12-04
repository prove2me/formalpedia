-- Prove2me | Theorems.hex_42.hex_c0.Thm_GlobalTheory_NoethLiftObj_red_descent
-- name    : GlobalTheory.NoethLiftObj.red_descent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:45.112685+00:00
-- url     : https://prove2.me/theorems/42c03eac-d0bb-59cf-850d-6cf0bb653723
-- title:
--   Noeth Lift Obj: red descent
-- statement:
--   The Noeth Lift Obj construction uses the red descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftOfNoetherianCase.lean#L91-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftOfNoetherianCase.lean#L91-L140

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubringStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftOfNoetherianCase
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
open Module
variable {S R S₀ R₀ : Type} [CommRing S] [CommRing R] [CommRing S₀] [CommRing R₀]
  {P P' P₀ P₀' : Type*} [AddCommGroup P] [Module S P] [AddCommGroup P'] [Module R P']
  [AddCommGroup P₀] [Module S₀ P₀] [AddCommGroup P₀'] [Module R₀ P₀']

theorem GlobalTheory.NoethLiftObj.red_descent [Module.Projective S P] [Module.Finite R P'] [Module.Projective R P']
    {σ : S →+* R} {π₁ : S →+* S₀} {π : R →+* R₀} {ρ : S₀ →+* R₀} (hρ : Function.Injective ρ)
    (hπ₁ : Function.Surjective π₁) (hsq : ∀ a, ρ (π₁ a) = π (σ a))
    (f : P →ₛₗ[σ] P') (r₁ : P →ₛₗ[π₁] P₀) (r : P' →ₛₗ[π] P₀') (f₀ : P₀ →ₛₗ[ρ] P₀')
    (hc : ∀ c, r (f c) = f₀ (r₁ c))
    (hf : Submodule.span R (Set.range f) = ⊤) (hr₁ : Submodule.span S₀ (Set.range r₁) = ⊤)
    (ef : ∀ x : Dual S P, ∃ x' : Dual R P', ∀ c, x' (f c) = σ (x c))
    (er : ∀ x : Dual R P', ∃ x' : Dual R₀ P₀', ∀ c, x' (r c) = π (x c))
    (ef₀ : ∀ x : Dual S₀ P₀, ∃ x' : Dual R₀ P₀', ∀ c, x' (f₀ c) = ρ (x c))
    (e : Dual R P' →ₗ[R] Dual R P') (he : ∀ x, e (e x) = e x) (e₁ : Dual S P →ₗ[S] Dual S P)
    (hee : ∀ (x : Dual S P) (x' : Dual R P'), (∀ c, x' (f c) = σ (x c)) → ∀ c, e x' (f c) = σ (e₁ x c))
    (W₀ : Submodule S₀ P₀) (W : Submodule R₀ P₀') (hW : W = Submodule.span R₀ (f₀ '' W₀))
    (H : ∀ y, y ∈ W.dualAnnihilator ↔ ∃ x ∈ LinearMap.range e, ∀ c, y (r c) = π (x c)) (y : Dual S₀ P₀) :
    y ∈ W₀.dualAnnihilator ↔ ∃ x ∈ LinearMap.range e₁, ∀ c, y (r₁ c) = π₁ (x c) := by sorry
