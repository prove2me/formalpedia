-- Prove2me | solution 1 for LiebMarcus.thm_choose_fact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:41:04.674246+00:00
-- url     : https://prove2.me/submissions/b3e7e1ad-6b46-42b3-acca-69ea2635eca1

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_b9.hex_ce.Thm_LiebMarcus_choose_self

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (q k : Nat) (hk : k ≤ q) :
    choose q k * fact k * fact (q - k) = fact q := by
  induction q generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [choose, fact]
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact]
    | succ j =>
      have hj : j ≤ n := by omega
      by_cases hjn : j = n
      · subst hjn
        rw [choose_self (j + 1)]
        simp [fact]
      · have hj1 : j + 1 ≤ n := by omega
        simp only [choose]
        have hsub1 : n + 1 - (j + 1) = n - j := by omega
        have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
        rw [hsub1]
        have ih1 := ih j hj
        have ih2 := ih (j + 1) hj1
        have hf1 : fact (j + 1) = (j + 1) * fact j := rfl
        have hf2 : fact (n - j) = (n - j) * fact (n - (j + 1)) := by
          conv => lhs; rw [hsub2]
          simp only [fact]
          have : n - (j + 1) + 1 = n - j := by omega
          rw [this]
        have hf3 : fact (n + 1) = (n + 1) * fact n := rfl
        rw [hf3]
        have lhs1 : choose n j * fact (j + 1) * fact (n - j) =
            (j + 1) * (choose n j * fact j * fact (n - j)) := by
          rw [hf1, Nat.mul_left_comm (choose n j) (j + 1) (fact j), Nat.mul_assoc]
        have lhs2 : choose n (j + 1) * fact (j + 1) * fact (n - j) =
            (n - j) * (choose n (j + 1) * fact (j + 1) * fact (n - (j + 1))) := by
          rw [hf2, Nat.mul_left_comm]
        rw [Nat.add_mul, Nat.add_mul, lhs1, lhs2, ih1, ih2, ← Nat.add_mul]
        have hsum : (j + 1) + (n - j) = n + 1 := by omega
        rw [hsum]
