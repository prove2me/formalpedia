-- Prove2me | solution 1 for P2M_KStar_Selmer_length_add_of_exact__a604a417fade
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:51:12.953672+00:00
-- url     : https://prove2.me/submissions/494063d0-0847-4b5d-a686-71a2fc4b5a83

import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
import Definitions.hex_a5.hex_0b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {R : Type*} [Ring R] {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
namespace KStar.Selmer
theorem _root_.solution (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hh : Function.Surjective h) :
    Module.length R A + Module.length R C = Module.length R B + Module.length R D := by
  have h1 : Module.length R B = Module.length R A + Module.length R (LinearMap.range g) := by
    refine Module.length_eq_add_of_exact f g.rangeRestrict hf g.surjective_rangeRestrict ?_
    intro x
    rw [← hfg x]
    exact Subtype.ext_iff
  have h2 : Module.length R C = Module.length R (LinearMap.range g) + Module.length R D := by
    refine Module.length_eq_add_of_exact (LinearMap.range g).subtype h
      (Submodule.injective_subtype _) hh ?_
    intro x
    rw [hgh x]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  rw [h1, h2, add_assoc]
end KStar.Selmer
