-- Prove2me | solution 1 for IncoherentPurity.Adaptive.optimal_copy_complexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:53:57.171883+00:00
-- url     : https://prove2.me/submissions/898b5799-d2d9-4781-9f5f-ae6dff332d8f

import Theorems.hex_5b.hex_f7.Thm_IncoherentPurity_Adaptive_nonadaptive_upper
import Theorems.hex_a6.hex_d9.Thm_IncoherentPurity_Adaptive_adaptive_upper
import Theorems.hex_72.hex_35.Thm_IncoherentPurity_Adaptive_prior_lower
import Theorems.hex_1b.hex_a3.Thm_IncoherentPurity_Adaptive_precision_lower

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

theorem solution : ∃ (c C ε₀ : ℝ) (d₀ : ℕ),
  0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ 1 < d₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    (∃ (N : ℕ) (P : Protocol d), Succeeds P N ε ∧ (N : ℝ) ≤ C * rate d ε) ∧
    (∀ (N : ℕ) (P : Protocol d), Succeeds P N ε → c * rate d ε ≤ (N : ℝ)) := by
  obtain ⟨C1, hC1, hU1⟩ := nonadaptive_upper
  obtain ⟨C2, hC2, hU2⟩ := adaptive_upper
  obtain ⟨c1, e1, d1, hc1, he1, hd1, hL1⟩ := prior_lower
  obtain ⟨c2, e2, d2, hc2, he2, hd2, hL2⟩ := precision_lower
  refine ⟨min c1 c2 / 2, max C1 C2, min (min e1 e2) (1/4), max d1 d2, by positivity,
    lt_max_of_lt_left hC1, by positivity, lt_max_of_lt_left hd1, ?_⟩
  intro d hd ε hε hεle
  have hd1' : d1 ≤ d := le_trans (le_max_left _ _) hd
  have hd2' : d2 ≤ d := le_trans (le_max_right _ _) hd
  have hε1 : ε ≤ e1 := le_trans hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε2 : ε ≤ e2 := le_trans hεle (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε4 : ε ≤ 1/4 := le_trans hεle (min_le_right _ _)
  have hdpos : (0:ℝ) < d := by
    have : (1:ℕ) < d := lt_of_lt_of_le hd1 hd1'
    exact_mod_cast (show 0 < d by omega)
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hA0 : 0 ≤ (d:ℝ) / ε^2 := by positivity
  have hB0 : 0 ≤ (d:ℝ) * Real.sqrt d / ε := by positivity
  have hC0 : 0 ≤ (d:ℝ)^2 / ε := by positivity
  have hD0 : 0 ≤ Real.sqrt d / ε^2 := by positivity
  constructor
  · by_cases hcase : (d : ℝ) / ε^2 + (d : ℝ) * Real.sqrt d / ε ≤ (d : ℝ)^2 / ε + Real.sqrt d / ε^2
    · have h2 : 2 ≤ d := by have := lt_of_lt_of_le hd1 hd1'; omega
      obtain ⟨N, P, -, hS, hN⟩ := hU1 d h2 ε hε hε4
      refine ⟨N, P, hS, ?_⟩
      have hr : rate d ε = (d : ℝ) / ε^2 + (d : ℝ) * Real.sqrt d / ε := by
        unfold rate; exact min_eq_left hcase
      rw [hr]
      calc (N:ℝ) ≤ C1 * max ((d : ℝ)*Real.sqrt d/ε) ((d : ℝ)/ε^2) := hN
        _ ≤ C1 * ((d : ℝ) / ε^2 + (d : ℝ) * Real.sqrt d / ε) := by
          apply mul_le_mul_of_nonneg_left _ hC1.le
          exact max_le (by linarith) (by linarith)
        _ ≤ max C1 C2 * ((d : ℝ) / ε^2 + (d : ℝ) * Real.sqrt d / ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push_neg at hcase
      obtain ⟨N, P, hS, hN⟩ := hU2 d (by exact_mod_cast hdpos) ε hε
      refine ⟨N, P, hS, ?_⟩
      have hr : rate d ε = (d : ℝ)^2 / ε + Real.sqrt d / ε^2 := by
        unfold rate; exact min_eq_right hcase.le
      rw [hr]
      calc (N:ℝ) ≤ C2 * ((d : ℝ)^2 / ε + Real.sqrt d / ε^2) := hN
        _ ≤ max C1 C2 * ((d : ℝ)^2 / ε + Real.sqrt d / ε^2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · intro N P hS
    have h1 := hL1 d hd1' ε hε hε1 N P hS
    have h2 := hL2 d hd2' ε hε hε2 N P hS
    have hm1 : min c1 c2 ≤ c1 := min_le_left _ _
    have hm2 : min c1 c2 ≤ c2 := min_le_right _ _
    have hm0 : 0 < min c1 c2 := lt_min hc1 hc2
    have hN1 : min c1 c2 * max ((d : ℝ)*Real.sqrt d/ε) (Real.sqrt d/ε^2) ≤ N :=
      le_trans (mul_le_mul_of_nonneg_right hm1 (le_trans hB0 (le_max_left _ _))) h1
    have hN2 : min c1 c2 * min ((d : ℝ)/ε^2) ((d : ℝ)^2/ε) ≤ N :=
      le_trans (mul_le_mul_of_nonneg_right hm2 (le_min hA0 hC0)) h2
    unfold rate
    rcases le_total ((d : ℝ)/ε^2) ((d : ℝ)^2/ε) with h | h
    · rw [min_eq_left h] at hN2
      have : min c1 c2 * ((d : ℝ)*Real.sqrt d/ε) ≤ N :=
        le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hm0.le) hN1
      calc min c1 c2 / 2 * min ((d : ℝ) / ε^2 + (d : ℝ) * Real.sqrt d / ε)
            ((d : ℝ)^2 / ε + Real.sqrt d / ε^2)
          ≤ min c1 c2 / 2 * ((d : ℝ) / ε^2 + (d : ℝ) * Real.sqrt d / ε) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ N := by nlinarith
    · rw [min_eq_right h] at hN2
      have : min c1 c2 * (Real.sqrt d/ε^2) ≤ N :=
        le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hm0.le) hN1
      calc min c1 c2 / 2 * min ((d : ℝ) / ε^2 + (d : ℝ) * Real.sqrt d / ε)
            ((d : ℝ)^2 / ε + Real.sqrt d / ε^2)
          ≤ min c1 c2 / 2 * ((d : ℝ)^2 / ε + Real.sqrt d / ε^2) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ ≤ N := by nlinarith
