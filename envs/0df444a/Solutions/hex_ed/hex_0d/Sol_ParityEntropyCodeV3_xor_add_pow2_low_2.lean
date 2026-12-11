-- Prove2me | solution 2 for ParityEntropyCodeV3.xor_add_pow2_low
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:41:28.625069+00:00
-- url     : https://prove2.me/submissions/9d7d2f86-e70a-4195-89c0-da486517dc01

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
import Theorems.hex_8b.hex_0b.Thm_ParityEntropyCodeV3_add_two_pow_eq_xor

open ParityEntropyCodeV3

theorem solution (k i x : Nat) (hi : i < k) (hx : x < 2 ^ k) :
    (x + 2 ^ k) ^^^ (1 <<< i) = (x ^^^ (1 <<< i)) + 2 ^ k := by
  have hx' : x ^^^ (1 <<< i) < 2 ^ k := by
    have hi_lt : 1 <<< i < 2 ^ k := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by omega) hi
    exact Nat.xor_lt_two_pow hx hi_lt
  rw [add_two_pow_eq_xor k x hx, add_two_pow_eq_xor k (x ^^^ (1 <<< i)) hx']
  rw [Nat.xor_assoc, Nat.xor_comm (1 <<< k) (1 <<< i), ← Nat.xor_assoc]
