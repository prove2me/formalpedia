-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.popoviciu_lorentzian_holder_cubic_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:05:43.222725+00:00
-- url     : https://prove2.me/submissions/e21a2fbd-58ad-46a1-a7a3-250f0a60024b

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_15.hex_ec.Thm_ShapiroKaramataAczelVascGeometry_sq_eq_zero_int
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (a₀ a₁ y₀ y₁ : Int)
    (ha1 : 0 ≤ a₁) (ha : a₁ ≤ a₀) (hy1 : 0 ≤ y₁) (hy : y₁ ≤ y₀) :
    (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 - (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2
      = (a₀ * y₁ - a₁ * y₀) ^ 2 *
          (a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2)) ∧
    (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2 ≤ (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 ∧
    (0 < a₁ → 0 < y₁ → y₁ < y₀ →
      ((a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 = (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2 ↔ a₀ * y₁ = a₁ * y₀)) := by
  have hid : (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) ^ 3 - (a₀ ^ 3 - a₁ ^ 3) * (y₀ ^ 3 - y₁ ^ 3) ^ 2
      = (a₀ * y₁ - a₁ * y₀) ^ 2 *
          (a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2)) := by
    grind
  have hy3_nn : 0 ≤ y₀ ^ 3 - y₁ ^ 3 := by
    have hf : y₀ ^ 3 - y₁ ^ 3 = (y₀ - y₁) * (y₀ ^ 2 + y₀ * y₁ + y₁ ^ 2) := by grind
    rw [hf]
    exact Int.mul_nonneg (by omega)
      (by have := sq_nonneg_int y₀; have := sq_nonneg_int y₁; have := Int.mul_nonneg (by omega : 0 ≤ y₀) hy1; omega)
  have hay2_nn : 0 ≤ a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2 := by
    have h1 : y₁ ^ 2 ≤ y₀ ^ 2 := by
      have hf : y₀ ^ 2 - y₁ ^ 2 = (y₀ - y₁) * (y₀ + y₁) := by grind
      have hp := Int.mul_nonneg (by omega : 0 ≤ y₀ - y₁) (by omega : 0 ≤ y₀ + y₁)
      omega
    have hm1 := Int.mul_le_mul_of_nonneg_left h1 ha1
    have hm2 := Int.mul_le_mul_of_nonneg_right ha (sq_nonneg_int y₀)
    omega
  have hfac_nn : 0 ≤ a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) := by
    have t1 : 0 ≤ a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) := Int.mul_nonneg (Int.mul_nonneg (by omega) hy1) hy3_nn
    have t2 : 0 ≤ a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) := Int.mul_nonneg (Int.mul_nonneg ha1 (by omega)) hy3_nn
    have t3 : 0 ≤ y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) := Int.mul_nonneg (Int.mul_nonneg (by omega) hy1) hay2_nn
    omega
  have hprod_nn := Int.mul_nonneg (sq_nonneg_int (a₀ * y₁ - a₁ * y₀)) hfac_nn
  refine ⟨hid, by omega, ?_⟩
  intro ha1p hy1p hylt
  have hy3_pos : 0 < y₀ ^ 3 - y₁ ^ 3 := by
    have hf : y₀ ^ 3 - y₁ ^ 3 = (y₀ - y₁) * (y₀ ^ 2 + y₀ * y₁ + y₁ ^ 2) := by grind
    rw [hf]
    have hy1sq : 0 < y₁ ^ 2 := by
      have hsq : y₁ ^ 2 = y₁ * y₁ := by grind
      rw [hsq]
      exact Int.mul_pos hy1p hy1p
    exact Int.mul_pos (by omega) (by have := sq_nonneg_int y₀; have := Int.mul_nonneg (by omega : 0 ≤ y₀) hy1; omega)
  have hfac_pos : 0 < a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) := by
    have t1 : 0 < a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) := Int.mul_pos (Int.mul_pos (by omega) hy1p) hy3_pos
    have t2 : 0 ≤ a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) := Int.mul_nonneg (Int.mul_nonneg ha1 (by omega)) hy3_nn
    have t3 : 0 ≤ y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2) := Int.mul_nonneg (Int.mul_nonneg (by omega) hy1) hay2_nn
    omega
  constructor
  · intro heq
    have hz : (a₀ * y₁ - a₁ * y₀) ^ 2 *
        (a₀ * y₁ * (y₀ ^ 3 - y₁ ^ 3) + a₁ * y₀ * (y₀ ^ 3 - y₁ ^ 3) + y₀ * y₁ * (a₀ * y₀ ^ 2 - a₁ * y₁ ^ 2)) = 0 := by
      omega
    have hsq0 : (a₀ * y₁ - a₁ * y₀) ^ 2 = 0 := by
      by_cases h0 : (a₀ * y₁ - a₁ * y₀) ^ 2 = 0
      · exact h0
      · have hp : 0 < (a₀ * y₁ - a₁ * y₀) ^ 2 := by have := sq_nonneg_int (a₀ * y₁ - a₁ * y₀); omega
        have := Int.mul_pos hp hfac_pos; omega
    have e := sq_eq_zero_int hsq0
    omega
  · intro hprop
    have hz : a₀ * y₁ - a₁ * y₀ = 0 := by omega
    rw [hz] at hid; grind
