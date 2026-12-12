-- Prove2me | solution 1 for WalshScramble.central_binom_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:37:41.880925+00:00
-- url     : https://prove2.me/submissions/edbda0cd-b813-49e2-bed2-f861efd70004

import Mathlib
import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem binom_eq_choose' : ∀ n k : Nat, binom n k = n.choose k
  | _, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, k + 1 => by
    rw [binom, binom_eq_choose' n k, binom_eq_choose' n (k+1), Nat.choose_succ_succ]

theorem solution (m : Nat) (hm : 1 ≤ m) :
    2 ^ (2 * m) ≤ 2 * m * binom (2 * m) m := by
  rw [binom_eq_choose', pow_mul]
  have := Nat.four_pow_le_two_mul_self_mul_centralBinom m hm
  rw [Nat.centralBinom_eq_two_mul_choose] at this
  norm_num at this ⊢
  exact this
