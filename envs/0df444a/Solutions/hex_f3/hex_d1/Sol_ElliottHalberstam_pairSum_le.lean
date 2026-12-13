-- Prove2me | solution 1 for ElliottHalberstam.pairSum_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:18:46.208051+00:00
-- url     : https://prove2.me/submissions/f926f368-00ba-4eb0-bf4e-33723de67f25

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm
import Theorems.hex_fc.hex_88.Thm_ElliottHalberstam_sum_card_divisors_le
import Theorems.hex_b9.hex_3e.Thm_ElliottHalberstam_sum_divisors_sq_sub_sq_le
import Theorems.hex_a1.hex_14.Thm_ElliottHalberstam_sum_divisors_pow_sub_pow_le
import Theorems.hex_b3.hex_cd.Thm_ElliottHalberstam_natLog_le

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem kroot_pow_le {k : ℕ} (hk : k ≠ 0) (X : ℕ) : kroot k X ^ k ≤ X :=
  Nat.findGreatest_spec (P := fun y ↦ y ^ k ≤ X) (Nat.zero_le X) (by simp [zero_pow hk])

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {k X : ℕ} (hk : 2 ≤ k) (hkL : k ≤ Nat.log 2 X) {x : ℝ} (hx : (X : ℝ) ≤ x) :
    ((∑ p ∈ Icc 1 (kroot k X) ×ˢ Icc 1 (kroot k X), #(p.2 ^ k - p.1 ^ k).divisors : ℕ) : ℝ) ≤
      4 * x * (2 + Real.log x) ^ 2 := by
  have hX : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with rfl | h
    · simp at hkL; omega
    · exact h
  have hx1 : (1 : ℝ) ≤ x := (by exact_mod_cast hX : (1 : ℝ) ≤ X).trans hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  set y := kroot k X with hy
  have hyk : y ^ k ≤ X := kroot_pow_le (by omega) X
  set ℓ := 2 + Real.log x with hℓ
  rcases Nat.eq_zero_or_pos y with h0 | hypos
  · rw [h0]; simp; positivity
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hypos
  have hykR : (y : ℝ) ^ k ≤ x := (by exact_mod_cast hyk : (y : ℝ) ^ k ≤ X).trans hx
  have hyx : (y : ℝ) ≤ x := (le_self_pow₀ hy1 (by omega)).trans hykR
  have hlogy : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  rcases eq_or_lt_of_le hk with rfl | hk3
  · -- squares
    have h := sum_divisors_sq_sub_sq_le y
    have hd := sum_card_divisors_le (2 * y)
    have hlog2y : Real.log ((2 * y : ℕ) : ℝ) ≤ 1 + Real.log x := by
      push_cast
      rw [Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_two_lt_d9
      linarith
    have hd' : ((∑ u ∈ Icc 1 (2 * y), #u.divisors : ℕ) : ℝ) ≤ 2 * y * ℓ := by
      refine hd.trans ?_
      push_cast
      have : (0 : ℝ) ≤ 2 * y := by positivity
      push_cast at hlog2y
      nlinarith
    calc ((∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ 2 - p.1 ^ 2).divisors : ℕ) : ℝ)
        ≤ ((∑ u ∈ Icc 1 (2 * y), #u.divisors : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
      _ ≤ (2 * y * ℓ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2
      _ = 4 * (y : ℝ) ^ 2 * ℓ ^ 2 := by ring
      _ ≤ 4 * x * ℓ ^ 2 := by gcongr
  · -- higher powers
    have h := sum_divisors_pow_sub_pow_le (k := k) (by omega) y
    have hd := sum_card_divisors_le y
    have hkR : (k : ℝ) ≤ 2 * Real.log x :=
      (Nat.cast_le.2 hkL).trans (natLog_le hx1 hx)
    have hpow : (y : ℝ) ^ (k - 1) * y = (y : ℝ) ^ k := by
      rw [← pow_succ]; congr 1; omega
    calc ((∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ k - p.1 ^ k).divisors : ℕ) : ℝ)
        ≤ ((2 * k * y ^ (k - 1) * ∑ u ∈ Icc 1 y, #u.divisors : ℕ) : ℝ) := by exact_mod_cast h
      _ = 2 * k * (y : ℝ) ^ (k - 1) * ((∑ u ∈ Icc 1 y, #u.divisors : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 * k * (y : ℝ) ^ (k - 1) * (y * (1 + Real.log y)) := by gcongr
      _ = 2 * k * ((y : ℝ) ^ (k - 1) * y) * (1 + Real.log y) := by ring
      _ ≤ 2 * (2 * Real.log x) * x * ℓ := by
          rw [hpow]
          have : 1 + Real.log y ≤ ℓ := by rw [hℓ]; linarith
          gcongr
      _ ≤ 4 * x * ℓ ^ 2 := by
          have : Real.log x ≤ ℓ := by rw [hℓ]; linarith
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x) (by linarith : (0 : ℝ) ≤ ℓ)]
