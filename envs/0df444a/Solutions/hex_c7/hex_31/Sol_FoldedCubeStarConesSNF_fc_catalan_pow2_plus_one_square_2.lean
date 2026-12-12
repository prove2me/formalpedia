-- Prove2me | solution 2 for FoldedCubeStarConesSNF.fc_catalan_pow2_plus_one_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:22:26.931476+00:00
-- url     : https://prove2.me/submissions/da0adb73-e487-44e5-b0cc-ceadb56717b1

import Theorems.hex_90.hex_e0.Thm_FoldedCubeStarConesSNF_pow2_mul_odd_eq_one

open FoldedCubeStarConesSNF

theorem solution (k a : Nat) (hk : 1 ≤ k) (hsq : 2 ^ k + 1 = a * a) :
    k = 3 ∧ a = 3 := by
  have ha_odd : a % 2 = 1 := by
    have hp2 : 2 ^ k % 2 = 0 := by
      have hk1 : k = (k - 1) + 1 := by omega
      rw [hk1, Nat.pow_succ]; omega
    rcases Nat.mod_two_eq_zero_or_one a with he | ho
    · have : (a * a) % 2 = 0 := by rw [Nat.mul_mod, he]
      omega
    · exact ho
  have hfac : (a - 1) * (a + 1) = 2 ^ k := by
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | hp
      · omega
      · exact hp
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have haa : a ≤ a * a := Nat.le_mul_self a
    omega
  have ha_lt_5 : a < 5 := by
    rcases (by omega : a < 5 ∨ 5 ≤ a) with ha5 | hge
    · exact ha5
    · rcases Nat.mod_two_eq_zero_or_one ((a - 1) / 2) with he | ho
      · have hodd2 : ((a + 1) / 2) % 2 = 1 := by omega
        have hmul : ((a + 1) / 2) * (2 * (a - 1)) = 2 ^ k := by
          have h1 : 2 * ((a + 1) / 2) = a + 1 := by omega
          calc ((a + 1) / 2) * (2 * (a - 1))
              = 2 * ((a + 1) / 2) * (a - 1) := by rw [Nat.mul_comm 2 (a - 1), ← Nat.mul_assoc, Nat.mul_right_comm ((a + 1) / 2) (a - 1) 2, Nat.mul_comm ((a + 1) / 2) 2]
            _ = (a + 1) * (a - 1) := by rw [h1]
            _ = (a - 1) * (a + 1) := Nat.mul_comm (a + 1) (a - 1)
            _ = 2 ^ k := hfac
        have h1 := pow2_mul_odd_eq_one k ((a + 1) / 2) (2 * (a - 1)) hmul hodd2
        omega
      · have hmul : ((a - 1) / 2) * (2 * (a + 1)) = 2 ^ k := by
          have h1 : 2 * ((a - 1) / 2) = a - 1 := by omega
          calc ((a - 1) / 2) * (2 * (a + 1))
              = (2 * ((a - 1) / 2)) * (a + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm ((a - 1) / 2) 2]
            _ = (a - 1) * (a + 1) := by rw [h1]
            _ = 2 ^ k := hfac
        have h1 := pow2_mul_odd_eq_one k ((a - 1) / 2) (2 * (a + 1)) hmul ho
        omega
  have hpow2 : 2 ≤ 2 ^ k := by
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, Nat.pow_succ]
    have hp : 1 ≤ 2 ^ (k - 1) := Nat.pow_pos (by omega)
    omega
  have ha3 : a = 3 := by
    rcases (by omega : a = 1 ∨ a = 3) with rfl | rfl
    · omega
    · rfl
  subst ha3
  have hpow9 : 2 ^ k = 8 := by omega
  have hk3 : k = 3 := by
    rcases Nat.lt_or_ge k 3 with hlt | hge
    · have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl <;> simp at hpow9
    · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
      · rfl
      · have h16 : 16 ≤ 2 ^ k := by
          have hle : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hgt
          have hv : 2 ^ 4 = 16 := by decide
          omega
        omega
  exact ⟨hk3, rfl⟩
