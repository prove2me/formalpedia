-- Prove2me | solution 1 for ListReplicableBias.LowerBound.theorem_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:44:30.489283+00:00
-- url     : https://prove2.me/submissions/973f6557-877e-439a-a8ab-bcd8757df20a

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability
import Theorems.hex_97.hex_b7.Thm_ListReplicableBias_LowerBound_explicit_bound

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LRBMainAux

lemma log_bound (x : ℝ) (hx : 1000 ≤ x) : 20 * Real.log (2 * (x + 1)) ≤ x := by
  have hpos : 0 < 2 * (x + 1) := by linarith
  have h1 : Real.log (2 * (x + 1)) ≤ x / 20 := by
    rw [Real.log_le_iff_le_exp hpos]
    have h3 := Real.pow_div_factorial_le_exp (x := x / 20) (by linarith) 3
    have hf : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf] at h3
    have : 2 * (x + 1) ≤ (x / 20) ^ 3 / 6 := by
      rw [le_div_iff₀ (by norm_num)]
      have hx2 : (1000 : ℝ) * 1000 ≤ x * x := by nlinarith
      nlinarith
    linarith
  linarith

lemma log_two_mul (x : ℝ) (hx : 3 ≤ x) : Real.log (2 * (x + 1)) ≤ 2 * Real.log x := by
  have h : 2 * Real.log x = Real.log (x ^ 2) := by
    rw [Real.log_pow]; norm_num
  rw [h]
  apply Real.log_le_log (by linarith)
  nlinarith

end LRBMainAux

open ListReplicableBias.LowerBound in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ ε δ : ℝ, ε ∈ Set.Ioo (0 : ℝ) (1 / 8) → δ ∈ Set.Ioo (0 : ℝ) (1 / 8) →
      ∀ (N : ℕ) (A : SamplingAlgorithm d N), IsListReplicable A (d + 1) ε δ →
        c * (d : ℝ) ^ 2 / (ε ^ 2 * Real.log (d : ℝ)) ≤ (N : ℝ) := by
  refine ⟨3 / 25600, by norm_num, 1000, ?_⟩
  intro d hd ε δ hε hδ N A hA
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hb := explicit_bound A ε δ hε hδ (LRBMainAux.log_bound d hdR) hA
  have hε0 : 0 < ε := hε.1
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log (2 * ((d : ℝ) + 1)) := Real.log_pos (by linarith)
  have hle := LRBMainAux.log_two_mul d (by linarith)
  refine le_trans ?_ hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have he2 : (0 : ℝ) < ε ^ 2 := by positivity
  have : (3 / 25600 : ℝ) * Real.log (2 * ((d : ℝ) + 1)) ≤ (3 / 12800) * Real.log d := by
    linarith
  have := mul_le_mul_of_nonneg_left this (mul_nonneg hd2 he2.le)
  nlinarith
