-- Prove2me | solution 1 for WalshScramble.walsh_sep_xorPerm_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:37:10.983578+00:00
-- url     : https://prove2.me/submissions/7afc7f8f-a816-4da4-96e1-f385920597b7

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_db.hex_2f.Thm_WalshScramble_walsh_xorPerm_equivariance

open WalshScramble

theorem solution (k τ : Nat) (hτ : τ < 2 ^ k) (x : Nat → Bool) :
    inWalshSep k (xorPerm τ x) ↔ inWalshSep k x := by
  constructor
  · intro ⟨j, hj, h0⟩
    rw [walsh_xorPerm_equivariance k j τ hτ x] at h0
    refine ⟨j, hj, ?_⟩
    unfold walshChar bitSign at h0
    cases htb : Nat.testBit τ j <;> rw [htb] at h0 <;> simp at h0 <;> omega
  · intro ⟨j, hj, h0⟩
    refine ⟨j, hj, ?_⟩
    rw [walsh_xorPerm_equivariance k j τ hτ x, h0, Int.mul_zero]
