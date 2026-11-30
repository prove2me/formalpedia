-- Prove2me | solution 1 for GlobalTheory.EvenLatIwasawa.hform_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:04:15.887095+00:00
-- url     : https://prove2.me/submissions/6384557e-2b0f-49bc-8ee5-5913eb548270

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
theorem _root_.solution (u v w : Fin n → A) : hform σ J (u + v) w = hform σ J u w + hform σ J v w := by
  simp only [hform, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
end GlobalTheory.EvenLatIwasawa
