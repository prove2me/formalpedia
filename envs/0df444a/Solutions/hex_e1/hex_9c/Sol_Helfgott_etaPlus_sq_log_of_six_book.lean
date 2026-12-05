-- Prove2me | solution 1 for Helfgott.etaPlus_sq_log_of_six_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T11:13:19.988138+00:00
-- url     : https://prove2.me/submissions/184575bf-a53c-4788-92b1-c2c98fa94116

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Mathlib

open Real MeasureTheory
open scoped BigOperators Classical

theorem solution {x A B C0 C1 Q0 Q1 : ℝ} (hx : (1 : ℝ) ≤ x)
    (hEq : (∫ t in Set.Ioi 0, Helfgott.etaPlus t ^ 2 * Real.log (x * t)) =
      Real.log x * A + B + 2 * Real.log x * C0 + 2 * C1 + Real.log x * Q0 + Q1)
    (hA1 : 0.640205997 ≤ A) (hA2 : A ≤ 0.640205998)
    (hB1 : -0.02109479 ≤ B) (hB2 : B ≤ -0.02109477)
    (hC0 : |C0| ≤ (6069 : ℝ) / 16000000000)
    (hC1 : |C1| ≤ (743 : ℝ) / 8000000000)
    (hQ0a : 0 ≤ Q0) (hQ0b : Q0 ≤ (23 : ℝ) / 200000000)
    (hQ1 : |Q1| ≤ (851 : ℝ) / 10000000000) :
    |(∫ t in Set.Ioi 0, Helfgott.etaPlus t ^ 2 * Real.log (x * t)) -
        (0.640206 * Real.log x - 0.021095)| ≤
      1.95e-6 * Real.log x + 5.3e-7 := by
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hC0' := abs_le.mp hC0
  have hC1' := abs_le.mp hC1
  have hQ1' := abs_le.mp hQ1
  rw [hEq, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hA1 hL0,
      mul_le_mul_of_nonneg_left hC0'.1 hL0,
      mul_le_mul_of_nonneg_left hQ0a hL0]
  · nlinarith [mul_le_mul_of_nonneg_left hA2 hL0,
      mul_le_mul_of_nonneg_left hC0'.2 hL0,
      mul_le_mul_of_nonneg_left hQ0b hL0]
