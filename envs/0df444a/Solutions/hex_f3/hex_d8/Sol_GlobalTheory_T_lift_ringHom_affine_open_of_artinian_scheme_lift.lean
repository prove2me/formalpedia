-- Prove2me | solution 1 for GlobalTheory.T.lift_ringHom_affine_open_of_artinian_scheme_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:38:08.038248+00:00
-- url     : https://prove2.me/submissions/f849ac66-e618-4b6c-869c-2b1e0b1d6cba

import Mathlib
import Definitions.hex_c3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftRingHomAffineOpenOfArtinianSchemeLift
import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_bc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftRingHomAffineOpenOfArtinianSchemeLiftStatement
import Theorems.hex_55.hex_79.Thm_GlobalTheory_lift_ringHom_of_scheme_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Type) [CommRing B] (X : Scheme.{0}) (s : X ⟶ Sp B), (∀ (C C₀ : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] [CommRing C₀] (π : C →+* C₀), Function.Surjective π → RingHom.ker π ^ 2 = ⊥ → ∀ (t : Sp C ⟶ Sp B) (x₀ : Sp C₀ ⟶ X), x₀ ≫ s = spMap π ≫ t → ∃ x : Sp C ⟶ X, spMap π ≫ x = x₀ ∧ x ≫ s = t) → ∀ (U : (Sp B).Opens), IsAffineOpen U → ∀ (V : X.Opens), IsAffineOpen V → ∀ (e : V ≤ s ⁻¹ᵁ U), (∀ (C C₀ : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] [CommRing C₀] (π : C →+* C₀), Function.Surjective π → RingHom.ker π ^ 2 = ⊥ → ∀ (β : Γ(Sp B, U) →+* C) (φ₀ : Γ(X, V) →+* C₀), φ₀.comp ((s.appLE U V e).hom) = π.comp β → ∃ φ : Γ(X, V) →+* C, π.comp φ = φ₀ ∧ φ.comp ((s.appLE U V e).hom) = β) := by
  first | exact @GlobalTheory.lift_ringHom_of_scheme_lift | exact GlobalTheory.lift_ringHom_of_scheme_lift | (intros; apply GlobalTheory.lift_ringHom_of_scheme_lift <;> assumption)
end _root_.GlobalTheory.T
