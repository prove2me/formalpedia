-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.class_expect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:22:56.411284+00:00
-- url     : https://prove2.me/submissions/ec5ecd64-3139-4c22-851d-c5fc8b004156

import Mathlib

set_option autoImplicit false

open MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Finset ℤ) (w : ℤ → ℝ) (E : ℤ → Set Ω) (hEm : ∀ s, MeasurableSet (E s))
    (n δ κ : ℝ) (hn : 1 < n) (hw : ∀ s ∈ U, 0 ≤ w s) (hsum : ∑ s ∈ U, w s ≤ n ^ 2) (hκ : 0 ≤ κ)
    (hE : ∀ s ∈ U, μ.real (E s) ≤ κ / (n ^ (2 - δ) * Real.log n ^ 2)) :
    ∫ ω, ∑ s ∈ U, w s * (E s).indicator (fun _ => (1 : ℝ)) ω ∂μ ≤ κ * n ^ δ / Real.log n ^ 2 := by
  have hl : 0 < Real.log n := Real.log_pos hn
  have hn0 : 0 < n := by linarith
  have hnd : 0 < n ^ (2 - δ) := Real.rpow_pos_of_pos hn0 _
  have hint : ∀ s ∈ U, Integrable (fun ω => w s * (E s).indicator (fun _ => (1 : ℝ)) ω) μ :=
    fun s _ => ((integrable_const (1 : ℝ)).indicator (hEm s)).const_mul _
  rw [integral_finset_sum U hint]
  have hval : ∀ s ∈ U, ∫ ω, w s * (E s).indicator (fun _ => (1 : ℝ)) ω ∂μ = w s * μ.real (E s) := by
    intro s _
    rw [integral_const_mul, integral_indicator_const _ (hEm s), smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hval]
  set q := κ / (n ^ (2 - δ) * Real.log n ^ 2) with hq
  have hq0 : 0 ≤ q := by positivity
  calc ∑ s ∈ U, w s * μ.real (E s) ≤ ∑ s ∈ U, w s * q :=
        Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (hE s hs) (hw s hs))
    _ = (∑ s ∈ U, w s) * q := by rw [Finset.sum_mul]
    _ ≤ n ^ 2 * q := mul_le_mul_of_nonneg_right hsum hq0
    _ = κ * n ^ δ / Real.log n ^ 2 := by
        rw [hq]
        have h2 : n ^ (2:ℝ) = n ^ (2 - δ) * n ^ δ := by rw [← Real.rpow_add hn0]; congr 1; ring
        rw [← Real.rpow_two, h2]
        field_simp
