-- Prove2me | solution 1 for GlobalTheory.T.smoothOfRelativeDimension_of_nilpotent_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:04:52.367131+00:00
-- url     : https://prove2.me/submissions/c177520a-4e5c-471d-9b6d-a4826de5c1fd

import Mathlib
import Definitions.hex_31.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfNilpotentReduction
import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfNilpotentReductionStatement
import Theorems.hex_63.hex_24.Thm_GlobalTheory_LiftDim_smoothOfRelativeDimension_of_reduction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R R₀ : Type) [CommRing R] [CommRing R₀] (π : R →+* R₀), Function.Surjective π → IsNilpotent (RingHom.ker π) →
    ∀ (g : ℕ) (X : Over (Sp R)) (X₀ : Over (Sp R₀)) (i : X₀.left ⟶ X.left), IsPullback i X₀.hom X.hom (spMap π) → Smooth X.hom →
    SmoothOfRelativeDimension g X₀.hom → SmoothOfRelativeDimension g X.hom := by
  first | exact @GlobalTheory.LiftDim.smoothOfRelativeDimension_of_reduction | exact GlobalTheory.LiftDim.smoothOfRelativeDimension_of_reduction | (intros; apply GlobalTheory.LiftDim.smoothOfRelativeDimension_of_reduction <;> assumption)
end _root_.GlobalTheory.T
