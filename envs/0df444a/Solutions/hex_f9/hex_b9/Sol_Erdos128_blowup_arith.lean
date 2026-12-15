-- Prove2me | solution 1 for Erdos128.blowup_arith
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:42.162185+00:00
-- url     : https://prove2.me/submissions/a28b400c-a215-479f-9161-35aaea1c9163

import Mathlib
import Definitions.hex_ca.hex_8f.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset
theorem solution (b0 b1 b2 b3 b4 : ℕ)
    (h3 : b2 + b4 ≤ b4 + b1)
    (h4 : b3 + b0 ≤ b4 + b1) (hle : b1 ≤ b4) (hs : 2 * (b1 + b4) + 1 < b0 + b1 + b2 + b3 + b4) :
    2 * ((b0 + b1 + b2 + b3 + b4) / 2 - (b1 + b4)) ≤ b2 ∧
      50 * (((b0 + b1 + b2 + b3 + b4) / 2 - (b1 + b4)) * b1) ≤ (b0 + b1 + b2 + b3 + b4) ^ 2 := by
  set n := b0 + b1 + b2 + b3 + b4 with hn
  set t := n / 2 - (b1 + b4) with ht
  have h2t : 2 * t ≤ b2 := by omega
  refine ⟨h2t, ?_⟩
  have hw : 2 * t ≤ b1 := by omega
  have hn' : 4 * b1 + 2 * t ≤ n := by omega
  have key : 50 * (t * b1) ≤ (4 * b1 + 2 * t) ^ 2 := by
    nlinarith [Nat.mul_le_mul hw hw, Nat.mul_le_mul_left t hw]
  calc 50 * (t * b1) ≤ (4 * b1 + 2 * t) ^ 2 := key
    _ ≤ n ^ 2 := Nat.pow_le_pow_left hn' 2
