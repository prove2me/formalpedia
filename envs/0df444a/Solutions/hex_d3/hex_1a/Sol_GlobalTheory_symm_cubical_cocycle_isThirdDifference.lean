-- Prove2me | solution 1 for GlobalTheory.symm_cubical_cocycle_isThirdDifference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:10:53.055065+00:00
-- url     : https://prove2.me/submissions/c23d5f69-25e9-4f82-8246-0e5e1bf2d431

import Mathlib
import Definitions.hex_39.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTwoCocycleFreeAbelianIsCoboundary
import Definitions.hex_7b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleTrivialization
import Theorems.hex_a2.hex_a3.Thm_GlobalTheory_CubeCoc_cubical_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] (A : Type) [CommGroup A] (f : X → X → X → A), (∀ a b c, f a b c = f b a c) → (∀ a b c, f a b c = f a c b) → (∀ x x' x'' y, f (x + x') x'' y * f x x' y = f x (x' + x'') y * f x' x'' y) → ∃ g : X → A, ∀ a a' b, f a a' b * (g (a + a') * g (a + b) * g (a' + b)) = g (a + a' + b) * g a * g a' * g b := by
  intro X _ _ A _ f hs1 hs2 hc
  obtain ⟨g, hg⟩ := CubeCoc.cubical_add (A := Additive A) (fun a b c => Additive.ofMul (f a b c))
    (fun a b c => by rw [hs1]) (fun a b c => by rw [hs2])
    (fun x x' x'' y => by
      show Additive.ofMul (f (x + x') x'' y * f x x' y) = Additive.ofMul (f x (x' + x'') y * f x' x'' y)
      rw [hc])
  exact ⟨fun x => Additive.toMul (g x), fun a a' b => congrArg Additive.toMul (hg a a' b)⟩
end GlobalTheory
