-- Prove2me | Theorems.hex_12.hex_53.Thm_GlobalTheory_NoethLiftObj_ann_bc
-- name    : GlobalTheory.NoethLiftObj.ann_bc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:53.448398+00:00
-- url     : https://prove2.me/theorems/12531ec7-ab55-54e2-878c-5316770642b2
-- title:
--   Noeth Lift Obj: ann bc
-- statement:
--   The Noeth Lift Obj construction uses the ann bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftOfNoetherianCase.lean#L142-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftOfNoetherianCase.lean#L142-L181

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

theorem GlobalTheory.NoethLiftObj.ann_bc {Q Q' : Type*} [AddCommGroup Q] [Module S Q] [AddCommGroup Q'] [Module R Q']
    [Module.Finite S P] [Module.Projective S P] {σ : S →+* R} (θ : Q ≃ₗ[S] P)
    (f : P →ₛₗ[σ] P') (g : Q →ₛₗ[σ] Q') (hf : Submodule.span R (Set.range f) = ⊤)
    (ef : ∀ x : Dual S P, ∃ x' : Dual R P', ∀ c, x' (f c) = σ (x c))
    (e : Dual R P' →ₗ[R] Dual R P') (e₁ : Dual S P →ₗ[S] Dual S P)
    (hee : ∀ (x : Dual S P) (x' : Dual R P'), (∀ c, x' (f c) = σ (x c)) → ∀ c, e x' (f c) = σ (e₁ x c))
    (W N : Submodule S Q) (hN : IsCompl W N) (W' : Submodule R Q') (hW : W' = Submodule.span R (g '' W))
    (H : ∀ x : Dual S P, x ∈ LinearMap.range e₁ ↔ ∀ c ∈ W, x (θ c) = 0)
    (u : Dual R Q') (v : Dual R P') (huv : ∀ c, u (g c) = v (f (θ c))) :
    u ∈ W'.dualAnnihilator ↔ v ∈ LinearMap.range e := by sorry
