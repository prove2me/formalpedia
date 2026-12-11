-- Prove2me | solution 1 for YoungMultichainReciprocity.choose_succ_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:45:06.681727+00:00
-- url     : https://prove2.me/submissions/1094e90b-cf61-484b-8454-b790354570a6

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_a8.hex_4e.Thm_YoungMultichainReciprocity_choose_one
import Theorems.hex_59.hex_5c.Thm_YoungMultichainReciprocity_choose_zero

open YoungMultichainReciprocity

theorem solution (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      rw [choose_one (n + 2), choose_zero (n + 1)]
      omega
    | succ k =>
      have ha := ih k
      have hb := ih (k + 1)
      have hdef : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
      rw [hdef, Nat.mul_add, hb]
      have hsplit : (k + 2) * choose (n + 1) (k + 1)
          = (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
        change ((k + 1) + 1) * choose (n + 1) (k + 1) = _
        rw [Nat.add_mul, Nat.one_mul]
      rw [hsplit, ha]
      have hdef2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      have hsplit2 : (n + 2) * choose (n + 1) (k + 1)
          = (n + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
        change ((n + 1) + 1) * choose (n + 1) (k + 1) = _
        rw [Nat.add_mul, Nat.one_mul]
      rw [hsplit2, hdef2, Nat.mul_add]
      omega
