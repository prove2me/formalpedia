-- Prove2me | solution 1 for GlobalTheory.PlaceExt.isInteger_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:00:45.207564+00:00
-- url     : https://prove2.me/submissions/6e249063-d851-4b05-8ef7-1f62a8e01829

import Mathlib
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_4a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAC
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_55.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemIntegralClosureOfMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.T0
open scoped TensorProduct
open GlobalTheory
open GlobalTheory.PlaceExt
variable {R R' : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing R']
  [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
variable {F F' : Type} [Field F] [Algebra R F] [IsFractionRing R F] [Field F'] [Algebra R' F']
  [IsFractionRing R' F'] [Algebra F F'] [Algebra R F'] [IsScalarTower R F F']
  [IsScalarTower R R' F']
namespace GlobalTheory.PlaceExt
theorem _root_.solution {f : F} (r' : R') (h : algebraMap R' F' r' = algebraMap F F' f) :
    ∃ r : R, algebraMap R F r = f := by
  rcases ValuationRing.isInteger_or_isInteger R f with hf | ⟨r, hr⟩
  · exact hf
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  have h1 : algebraMap R R' r * r' = 1 := by
    apply IsFractionRing.injective R' F'
    rw [map_mul, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R F F', hr, h,
      ← map_mul, inv_mul_cancel₀ hf0, map_one, map_one]
  have hu : IsUnit r := isUnit_of_map_unit (algebraMap R R') r (IsUnit.of_mul_eq_one _ h1)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  refine ⟨v, ?_⟩
  have h2 := congrArg (algebraMap R F) hv
  rw [map_mul, hr, map_one] at h2
  field_simp at h2
  exact h2
end GlobalTheory.PlaceExt
