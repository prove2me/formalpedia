-- Prove2me | solution 1 for WalshScramble.central_binom_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:37:31.013804+00:00
-- url     : https://prove2.me/submissions/42b466a0-c14e-4aae-8a28-0b59ea6b44a9

import Mathlib
import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem binom_eq_choose' : ∀ n k : Nat, binom n k = n.choose k
  | _, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, k + 1 => by
    rw [binom, binom_eq_choose' n k, binom_eq_choose' n (k+1), Nat.choose_succ_succ]

theorem solution (m : Nat) :
    (m + 1) * binom (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * binom (2 * m) m := by
  rw [binom_eq_choose', binom_eq_choose']
  exact Nat.succ_mul_centralBinom_succ m
