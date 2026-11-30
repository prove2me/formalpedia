-- Prove2me | solution 1 for GlobalTheory.MaxEvenLat.hform_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:37.373352+00:00
-- url     : https://prove2.me/submissions/2387fd11-da7c-409b-aa27-d18e6383abe3

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeAdelic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.MaxEvenLat
open Formalism.UG
variable {A : Type} [CommRing A] {n : ℕ}
namespace GlobalTheory.MaxEvenLat
theorem _root_.solution (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A) (x y z : Fin n → A) :
    hform σ J (x + y) z = hform σ J x z + hform σ J y z := by
  simp only [hform, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
end GlobalTheory.MaxEvenLat
