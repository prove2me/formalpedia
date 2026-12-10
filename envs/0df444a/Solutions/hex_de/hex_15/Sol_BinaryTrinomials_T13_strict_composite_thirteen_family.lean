-- Prove2me | solution 1 for BinaryTrinomials.T13_strict_composite_thirteen_family
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:54:29.012158+00:00
-- url     : https://prove2.me/submissions/12e9f396-0816-4468-80cc-417fd723da41

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Mathlib

open BinaryTrinomials

theorem pow4_eq (k : Nat) : pow4 k = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pow4, ih, Nat.pow_succ]; omega

theorem solution (t : Nat) :
    13 < M_mod (6 * t + 5) ∧ M_mod (6 * t + 5) % 13 = 0 := by
  unfold M_mod
  rw [pow4_eq, Nat.pow_add, Nat.pow_mul]
  have h : (4 ^ 6) ^ t % 13 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h2 : 0 < (4 ^ 6) ^ t := by positivity
  constructor <;> omega
