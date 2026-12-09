-- Prove2me | solution 1 for CyclePowerInertiaPhase.thm2b_antipodal_sum_s0_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:28:25.06184+00:00
-- url     : https://prove2.me/submissions/6e9aa3c0-4d32-489c-8ddb-44da6d811d09

import Definitions.hex_a3.hex_28.Def_CyclePowerInertiaPhaseCore_8VF9AH
import Theorems.hex_5f.hex_43.Thm_CyclePowerInertiaPhase_ceil_div_formula

open CyclePowerInertiaPhase

theorem solution (k q r : Nat) (hk : k ≥ 1) (hr : r ≤ k * q) :
    (r + k - 1) / k + (k * q - r + k - 1) / k = if r % k = 0 then q else q + 1 := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.add_sub_cancel, Nat.div_one, Nat.one_mul, Nat.mod_one, ↓reduceIte] at hr ⊢
    omega
  have hkpos : 0 < k := by omega
  have hdiv : k * (r / k) + r % k = r := Nat.div_add_mod r k
  have hlt : r % k < k := Nat.mod_lt r hkpos
  rw [ceil_div_formula k r hk2]
  match hr0 : r % k with
  | 0 =>
    simp only [↓reduceIte]
    have hqle : r / k ≤ q := by
      rcases Nat.lt_or_ge q (r / k) with hltq | hgeq
      · have hstep : k * (q + 1) ≤ k * (r / k) := Nat.mul_le_mul_left k hltq
        rw [Nat.mul_add, Nat.mul_one] at hstep; omega
      · exact hgeq
    have hB : k * q - r + k - 1 = (k - 1) + k * (q - r / k) := by
      rw [Nat.mul_sub_left_distrib]
      have : k * (r / k) ≤ k * q := Nat.mul_le_mul_left k hqle
      omega
    rw [hB, Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt (by omega : k - 1 < k), Nat.zero_add]; omega
  | r' + 1 =>
    have hne : ¬ (r' + 1 = 0) := by omega
    simp only [hne, ↓reduceIte]
    have hqlt : r / k + 1 ≤ q := by
      rcases Nat.lt_or_ge q (r / k + 1) with hltq | hgeq
      · have hstep : k * q ≤ k * (r / k) := Nat.mul_le_mul_left k (by omega)
        omega
      · exact hgeq
    have hB : k * q - r + k - 1 = (k - 1 - r' - 1) + k * (q - r / k) := by
      rw [Nat.mul_sub_left_distrib]
      have hle : k * (r / k + 1) ≤ k * q := Nat.mul_le_mul_left k hqlt
      rw [Nat.mul_add, Nat.mul_one] at hle; omega
    rw [hB, Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt (by omega : k - 1 - r' - 1 < k), Nat.zero_add]; omega
