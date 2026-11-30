-- Prove2me | solution 1 for GlobalTheory.CM.HermSq.IsSumOfNorms.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:40:33.74401+00:00
-- url     : https://prove2.me/submissions/b607bd31-cfdd-4351-a3a5-1afb0ac91238

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeForm
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultipleOfHermitianFormSumOfNorms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.HermSq
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (br : R →+* R)
variable {br}
namespace GlobalTheory.CM.HermSq
namespace IsSumOfNorms
theorem _root_.solution {B : M → M → R} (h : IsSumOfNorms br B) (Z : M →ₗ[R] M) :
    IsSumOfNorms br (fun x y => B (Z x) (Z y)) := by
  obtain ⟨J, _, l, hl⟩ := h
  exact ⟨J, inferInstance, fun k => l k ∘ₗ Z, fun x y => hl _ _⟩
end IsSumOfNorms
end GlobalTheory.CM.HermSq
