-- Prove2me | solution 1 for GlobalTheory.EvenLatIwasawa.hform_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:00:06.368605+00:00
-- url     : https://prove2.me/submissions/1b042f68-983d-473c-90e3-819f60a18dab

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}
namespace GlobalTheory.EvenLatIwasawa
theorem _root_.solution (u v : Fin n → A) : hform σ J u v = (σ ∘ u) ⬝ᵥ J *ᵥ v := by
  simp only [hform, dotProduct, Matrix.mulVec, Finset.mul_sum, Function.comp_apply, mul_assoc]
end GlobalTheory.EvenLatIwasawa
