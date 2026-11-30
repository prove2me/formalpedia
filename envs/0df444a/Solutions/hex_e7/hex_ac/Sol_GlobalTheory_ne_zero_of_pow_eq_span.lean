-- Prove2me | solution 1 for GlobalTheory.ne_zero_of_pow_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:32:13.382219+00:00
-- url     : https://prove2.me/submissions/163308e0-66fe-4bae-8006-7aef5903e7f0

import Mathlib
import Definitions.hex_0d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrescribedValuationDifferenceElements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain WithZero
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A : Type} [CommRing A] [IsDedekindDomain A]
    (P : Ideal A) (hP : P ≠ ⊥) (k : ℕ) (x : A) (hx : P ^ k = Ideal.span {x}) : x ≠ 0 := by
  have : P ^ k ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]; exact pow_ne_zero _ (by rwa [Ideal.zero_eq_bot])
  rwa [hx, Ne, Ideal.span_singleton_eq_bot] at this
end GlobalTheory
