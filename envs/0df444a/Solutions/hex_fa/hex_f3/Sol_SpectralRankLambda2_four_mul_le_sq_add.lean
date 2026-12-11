-- Prove2me | solution 1 for SpectralRankLambda2.four_mul_le_sq_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:13:02.484751+00:00
-- url     : https://prove2.me/submissions/510a5102-4fe0-4f5d-a3bc-d9f6bfe7a110

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem solution (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  cases Nat.decLe b a with
  | isTrue h =>
    have ha : a = (a - b) + b := by omega
    have h2 : a + b = (a - b) + 2 * b := by omega
    have hmul : a * b = (a - b) * b + b * b := by
      calc a * b = ((a - b) + b) * b := by rw [← ha]
        _ = (a - b) * b + b * b := Nat.add_mul _ _ _
    have hsq : (a + b) * (a + b) = 4 * (a * b) + (a - b) * (a - b) := by
      rw [h2, hmul]
      simp only [Nat.add_mul, Nat.mul_add]
      have t1 : (a - b) * (2 * b) = 2 * ((a - b) * b) := by ac_rfl
      have t2 : 2 * b * (a - b) = 2 * ((a - b) * b) := by ac_rfl
      have t3 : 2 * b * (2 * b) = 4 * (b * b) := by
        have : 2 * 2 = 4 := rfl
        calc 2 * b * (2 * b) = (2 * 2) * (b * b) := by ac_rfl
          _ = 4 * (b * b) := by rw [this]
      rw [t1, t2, t3]
      omega
    omega
  | isFalse h =>
    have hb : b = (b - a) + a := by omega
    have h2 : a + b = (b - a) + 2 * a := by omega
    have hmul : a * b = a * (b - a) + a * a := by
      calc a * b = a * ((b - a) + a) := by rw [← hb]
        _ = a * (b - a) + a * a := Nat.mul_add _ _ _
    have hsq : (a + b) * (a + b) = 4 * (a * b) + (b - a) * (b - a) := by
      rw [h2, hmul]
      simp only [Nat.add_mul, Nat.mul_add]
      have t1 : (b - a) * (2 * a) = 2 * (a * (b - a)) := by ac_rfl
      have t2 : 2 * a * (b - a) = 2 * (a * (b - a)) := by ac_rfl
      have t3 : 2 * a * (2 * a) = 4 * (a * a) := by
        have : 2 * 2 = 4 := rfl
        calc 2 * a * (2 * a) = (2 * 2) * (a * a) := by ac_rfl
          _ = 4 * (a * a) := by rw [this]
      rw [t1, t2, t3]
      omega
    omega
