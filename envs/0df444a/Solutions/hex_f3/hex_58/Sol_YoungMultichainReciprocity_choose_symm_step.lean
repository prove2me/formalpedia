-- Prove2me | solution 1 for YoungMultichainReciprocity.choose_symm_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:45:23.867984+00:00
-- url     : https://prove2.me/submissions/6806dfa4-6286-4a3d-80e3-2b2d114ed059

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_a8.hex_4e.Thm_YoungMultichainReciprocity_choose_one
import Theorems.hex_fb.hex_a5.Thm_YoungMultichainReciprocity_choose_succ_mul
import Theorems.hex_59.hex_5c.Thm_YoungMultichainReciprocity_choose_zero

open YoungMultichainReciprocity

theorem solution (n k : Nat) (hk : k ≤ n) :
    (n - k) * choose n k = (k + 1) * choose n (k + 1) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero =>
      rw [choose_zero (n + 1), choose_one (n + 1)]
      omega
    | succ k =>
      have hle : k ≤ n := by omega
      have hmul := choose_succ_mul n k
      have hmul2 := choose_succ_mul n (k + 1)
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub]
      have heq_mul : (k + 1) * ((n - k) * choose (n + 1) (k + 1))
          = (k + 1) * ((k + 2) * choose (n + 1) (k + 2)) := by
        calc
          (k + 1) * ((n - k) * choose (n + 1) (k + 1))
            = (n - k) * ((k + 1) * choose (n + 1) (k + 1)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) (n - k), Nat.mul_assoc]
          _ = (n - k) * ((n + 1) * choose n k) := by rw [hmul]
          _ = (n + 1) * ((n - k) * choose n k) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (n - k) (n + 1), Nat.mul_assoc]
          _ = (n + 1) * ((k + 1) * choose n (k + 1)) := by rw [ih k hle]
          _ = (k + 1) * ((n + 1) * choose n (k + 1)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (n + 1) (k + 1), Nat.mul_assoc]
          _ = (k + 1) * ((k + 2) * choose (n + 1) (k + 2)) := by rw [← hmul2]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) heq_mul
