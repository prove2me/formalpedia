-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.class_markov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:43:08.395333+00:00
-- url     : https://prove2.me/submissions/3e0ae5b9-f3a7-47ed-ac40-668b256f89e3

import Mathlib

set_option autoImplicit false

open MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY0 : ∀ ω, 0 ≤ Y ω) (hYi : Integrable Y μ) (n δ κ : ℝ) (hn : 1 < n)
    (hE : ∫ ω, Y ω ∂μ ≤ κ * n ^ δ / Real.log n ^ 2) :
    μ.real {ω | n ^ δ * Real.log n ^ 2 ≤ Y ω} ≤ κ / Real.log n ^ 4 := by
  have hl : 0 < Real.log n := Real.log_pos hn
  have hnd : 0 < n ^ δ := Real.rpow_pos_of_pos (by linarith) δ
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall hY0) hYi
    (n ^ δ * Real.log n ^ 2)
  have hP := measureReal_nonneg (μ := μ) (s := {ω | n ^ δ * Real.log n ^ 2 ≤ Y ω})
  set P := μ.real {ω | n ^ δ * Real.log n ^ 2 ≤ Y ω}
  have h1 : n ^ δ * Real.log n ^ 2 * P ≤ κ * n ^ δ / Real.log n ^ 2 := le_trans hm hE
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at h1
  have h2 : n ^ δ * (P * Real.log n ^ 4) ≤ n ^ δ * κ := by nlinarith
  exact le_of_mul_le_mul_left h2 hnd
