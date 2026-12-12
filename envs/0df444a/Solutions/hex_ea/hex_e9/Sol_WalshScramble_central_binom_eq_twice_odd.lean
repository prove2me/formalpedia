-- Prove2me | solution 1 for WalshScramble.central_binom_eq_twice_odd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:36:46.042399+00:00
-- url     : https://prove2.me/submissions/14748b69-9c94-4266-854d-1756853fd96a

import Mathlib
import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem binom_eq_choose' : ∀ n k : Nat, binom n k = n.choose k
  | _, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, k + 1 => by
    rw [binom, binom_eq_choose' n k, binom_eq_choose' n (k+1), Nat.choose_succ_succ]

theorem solution (m : Nat) :
    binom (2 * m + 2) (m + 1) = 2 * binom (2 * m + 1) m := by
  rw [binom_eq_choose', binom_eq_choose']
  have := Nat.choose_succ_succ (2*m+1) m
  have h2 := Nat.choose_symm_half m
  have h3 : (2*m+1).choose (m+1) = (2*m+1).choose m := by
    rw [← Nat.choose_symm_of_eq_add (n := 2*m+1) (a := m+1) (b := m)]; omega
  rw [show 2*m+2 = (2*m+1)+1 by ring, Nat.choose_succ_succ, h3]; ring
