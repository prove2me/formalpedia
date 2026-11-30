-- Prove2me | Theorems.hex_11.hex_30.Thm_UpperTheory_isIntegral_sections_of_integralHom_over_affine_chart
-- name    : UpperTheory.isIntegral_sections_of_integralHom_over_affine_chart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:41.537057+00:00
-- url     : https://prove2.me/theorems/1130b021-a680-4c61-b63b-9cb1f494e350
-- title:
--   Upper Theory: is Integral sections of integral Hom over affine chart
-- statement:
--   The Upper Theory construction uses the is Integral sections of integral Hom over affine chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsIntegralSectionsOfIntegralHomOverAffineChart.lean#L6-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsIntegralSectionsOfIntegralHomOverAffineChart.lean#L6-L95

import Mathlib
import Definitions.hex_78.hex_19.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackGamma
import Definitions.hex_e7.hex_a8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsIntegralSectionsOfIntegralHomOverAffineChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry

theorem UpperTheory.isIntegral_sections_of_integralHom_over_affine_chart :
    ∀ (A : Type) [CommRing A] {P Z U L : Scheme.{0}} (u : Z ⟶ L) (l : L ⟶ Spec (CommRingCat.of A)) (f : L ⟶ P),
        IsIntegralHom u → IsPullback f l (terminal.from P) (terminal.from _) →
        ∀ (O : P.Opens), IsAffineOpen O → ∀ (τ : Γ(P, O)), Subring.closure {τ} = ⊤ →
        ∀ (ι : U ⟶ Z) [IsOpenImmersion ι], Set.range ι = ((u ≫ f) ⁻¹ᵁ O : Set Z) →
        ∀ (h : (⊤ : U.Opens) ≤ (ι ≫ u ≫ f) ⁻¹ᵁ O) (x : Γ(U, ⊤)),
          IsIntegral (Subring.closure (Set.range ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (ι ≫ u ≫ l).appTop).hom ∪
            {((ι ≫ u ≫ f).appLE O ⊤ h).hom τ})) x := by sorry
