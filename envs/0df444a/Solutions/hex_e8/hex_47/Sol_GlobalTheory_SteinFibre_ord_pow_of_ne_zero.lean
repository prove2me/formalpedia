-- Prove2me | solution 1 for GlobalTheory.SteinFibre.ord_pow_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:01:55.447561+00:00
-- url     : https://prove2.me/submissions/c466fa90-64a4-4803-84e6-8ebbb9e806f4

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_55.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOrderMultiplicative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre
namespace GlobalTheory.SteinFibre
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (z : X) (f : X.functionField) (hf : f ≠ 0) (n : ℕ) :
    Scheme.ord (f ^ n) z = n * Scheme.ord f z := by
  induction n with
  | zero =>
    have h := Scheme.ord_mul (x := z) (one_ne_zero (α := X.functionField))
      (one_ne_zero (α := X.functionField))
    simp only [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ k ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero _ hf) hf, ih]
    push_cast
    ring
end GlobalTheory.SteinFibre
