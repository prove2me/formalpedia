-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.linearMap_pow_apply_comm_of_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:47:59.553781+00:00
-- url     : https://prove2.me/submissions/1acdda16-e545-4cb1-bd68-bac15e44ab8a

import Mathlib
import Definitions.hex_1a.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsMemMapEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
open Polynomial
variable {O M₁ M₂ : Type*} [CommRing O] [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂]
  [Module O M₂]
private theorem linearMap_mul_apply {M : Type*} [AddCommGroup M] [Module O M] (g h : M →ₗ[O] M)
    (x : M) : (g * h) x = g (h x) := rfl
end Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
open Polynomial
variable {O M₁ M₂ : Type*} [CommRing O] [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂]
  [Module O M₂]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
theorem _root_.solution (f : M₁ →ₗ[O] M₂) (d₁ : M₁ →ₗ[O] M₁) (d₂ : M₂ →ₗ[O] M₂)
    (hf : ∀ y, f (d₁ y) = d₂ (f y)) (k : ℕ) (y : M₁) : f ((d₁ ^ k) y) = (d₂ ^ k) (f y) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, linearMap_mul_apply, linearMap_mul_apply, ih, hf]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
