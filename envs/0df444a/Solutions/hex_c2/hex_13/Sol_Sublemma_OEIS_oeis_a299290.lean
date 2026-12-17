-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a299290
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:34.037339+00:00
-- url     : https://prove2.me/submissions/59ec94ef-19ac-463e-96d7-09e749716ef0

import Mathlib
import Definitions.hex_ff.hex_b8.Def_Sublemma_Rem_oeis_a299290

set_option autoImplicit false

open Problem

-- Same argument as the merged proof by @Masquer, with one parity-uniform closed form.

open Problem PowerSeries

theorem layers (r m : ℕ) : interiorLayers r m = 4 * (r : ℚ) * m - m * (m + 1) := by
  unfold interiorLayers
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem closed (n : ℕ) : a n = (21 + 3 * (-1) ^ n + 68 * n + 78 * n ^ 2 + 52 * n ^ 3) / 24 := by
  induction n with
  | zero => norm_num [a, shell]
  | succ n ih =>
    rw [a, Finset.sum_range_succ, ← a, ih, shell, layers]
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show (2 * t + 1) / 2 = t by omega, show (2 * t + 2) / 2 = t + 1 by omega]
      push_cast; simp [pow_succ, pow_mul]; ring
    · rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, show (2 * t + 1 + 2) / 2 = t + 1 by omega]
      push_cast; simp [pow_succ, pow_mul]; ring

theorem solution :
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X)) = 1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4) ∧
    (∀ n : ℕ, Even n → a n = (12 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12) ∧
    (∀ n : ℕ, Odd n → a n = (9 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12) ∧
    (∀ n : ℕ, 4 < n → a n = 3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) +
      3 * a (n - 4) - a (n - 5)) := by
  refine ⟨?_, fun n h => by rw [closed, h.neg_one_pow]; ring,
    fun n h => by rw [closed, h.neg_one_pow]; ring, fun n hn => ?_⟩
  · show mk a * ((1 - X) ^ 4 * (1 + X)) = (1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4 : PowerSeries ℚ)
    rw [show mk a * ((1 - X) ^ 4 * (1 + X)) = mk a - C 3 * (mk a * X ^ 1) + C 2 * (mk a * X ^ 2)
      + C 2 * (mk a * X ^ 3) - C 3 * (mk a * X ^ 4) + mk a * X ^ 5 by simp only [map_ofNat]; ring,
      show (1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = 1 + C 6 * X ^ 1
      + C 12 * X ^ 2 + C 6 * X ^ 3 + X ^ 4 by simp only [map_ofNat]; ring]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_one, coeff_mk]
    rcases lt_or_ge n 5 with h | h
    · interval_cases n <;> norm_num [closed]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp [closed, pow_succ]
      ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [closed, pow_succ]
    ring
