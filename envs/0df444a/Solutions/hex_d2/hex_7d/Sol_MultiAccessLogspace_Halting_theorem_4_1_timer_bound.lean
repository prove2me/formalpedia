-- Prove2me | solution 1 for MultiAccessLogspace.Halting.theorem_4_1_timer_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:00:15.629155+00:00
-- url     : https://prove2.me/submissions/4598c5ec-4ffd-4cb0-b785-e5aa8d9a53b4

import Mathlib
import Theorems.hex_d6.hex_5e.Thm_MultiAccessLogspace_Halting_lemma_3_4

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 1 ≤ n) (H : Fin (2 ^ (3 * n)) → Ω → ℕ∞)
    (hmeas : ∀ i, Measurable (H i))
    (hindep : iIndepFun H P)
    (hident : ∀ i j, IdentDistrib (H i) (H j) P P)
    (hmass : ∀ i, ∀ h : ℕ, 1 ≤ h → h ≤ 4 * n → P {ω | H i ω = (h : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ h) :
    P {ω | ¬ MultiAccessLogspace.Halting.IsHyporulerENat (4 * n) (4 * n)
      (List.ofFn fun i => H i ω)} ≤ 3 * (2 : ℝ≥0∞)⁻¹ ^ n := by
  refine (MultiAccessLogspace.Halting.lemma_3_4 P (4 * n) (4 * n) (2 ^ (3 * n)) (by omega) H hmeas
    hindep hident hmass).trans (le_of_eq ?_)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : 4 * (m + 1) - 1 = 3 * (m + 1) + m := by omega
  have e2 : 4 * (m + 1) = 3 * (m + 1) + (m + 1) := by omega
  have hxa : ((2 ^ (3 * (m + 1)) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (3 * (m + 1)) = 1 := by
    push_cast
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hq : (2 : ℝ≥0∞)⁻¹ ^ m = 2 * ((2 : ℝ≥0∞)⁻¹ ^ m * 2⁻¹) := by
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  rw [e1, e2, pow_add (2⁻¹ : ℝ≥0∞) (3 * (m + 1)) (m + 1), pow_add (2⁻¹ : ℝ≥0∞) (3 * (m + 1)) m,
    ← mul_add, ← mul_assoc, hxa, one_mul, pow_succ]
  calc _ = (2:ℝ≥0∞)⁻¹ ^ m * 2⁻¹ + (2:ℝ≥0∞)⁻¹ ^ m := by ring
    _ = (2:ℝ≥0∞)⁻¹ ^ m * 2⁻¹ + 2 * ((2:ℝ≥0∞)⁻¹ ^ m * 2⁻¹) := by rw [← hq]
    _ = _ := by ring
