-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.length_le_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:52:28.534139+00:00
-- url     : https://prove2.me/submissions/c78f4eb9-7d1a-4dc1-a1db-2a38a2e843cb

import Mathlib
import Definitions.hex_34.hex_07.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_CardOfIsFiniteLength

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2
open IsLocalRing
variable {O : Type*} [CommRing O]
  {A B C : Type*} [AddCommGroup A] [Module O A] [AddCommGroup B] [Module O B]
  [AddCommGroup C] [Module O C]
namespace Formalism.MainNotions.V.Pf.V2
theorem _root_.solution (f : A →ₗ[O] B) (g : B →ₗ[O] C) (h : Function.Exact f g) :
    Module.length O B ≤ Module.length O A + Module.length O C := by
  have h1 : Module.length O B =
      Module.length O (LinearMap.ker g) + Module.length O (LinearMap.range g) :=
    Module.length_eq_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
      (Submodule.injective_subtype _) g.surjective_rangeRestrict (by
        intro x
        constructor
        · intro hx
          refine ⟨⟨x, ?_⟩, rfl⟩
          have := congrArg Subtype.val hx
          simpa using this
        · rintro ⟨y, rfl⟩
          apply Subtype.ext
          simp)
  have h2 : Module.length O (LinearMap.ker g) ≤ Module.length O A := by
    have hk : LinearMap.ker g = LinearMap.range f := (LinearMap.exact_iff.mp h)
    rw [hk]
    exact Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have h3 : Module.length O (LinearMap.range g) ≤ Module.length O C :=
    Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.injective_subtype _)
  rw [h1]
  exact add_le_add h2 h3
end Formalism.MainNotions.V.Pf.V2
