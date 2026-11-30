-- Prove2me | solution 1 for GlobalTheory.HodgeConjLength.length_le_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:57:12.058353+00:00
-- url     : https://prove2.me/submissions/8efc9ac0-4af2-4dba-8544-b5284072cb7d

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C]
namespace GlobalTheory.HodgeConjLength
theorem _root_.solution (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : LinearMap.ker g ≤ LinearMap.range f) :
    Module.length R B ≤ Module.length R A + Module.length R C := by
  have h1 : Module.length R B =
      Module.length R (LinearMap.ker g) + Module.length R (LinearMap.range g) := by
    refine Module.length_eq_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
      (Submodule.subtype_injective _) g.surjective_rangeRestrict ?_
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  rw [h1]
  refine add_le_add ?_ (Module.length_le_of_injective _ (Submodule.subtype_injective _))
  exact (Module.length_le_of_injective _ (Submodule.inclusion_injective h)).trans
    (Module.length_le_of_surjective _ f.surjective_rangeRestrict)
end GlobalTheory.HodgeConjLength
