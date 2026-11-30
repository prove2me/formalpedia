-- Prove2me | solution 1 for FoundationsML.ModelSelection.tsybakov_noise_disagreement_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:47:50.573447+00:00
-- url     : https://prove2.me/submissions/5be30fcc-e8d0-4b58-886b-99f400b04633

import Theorems.hex_1a.hex_9b.Thm_FoundationsML_ModelSelection_tsybakov_noise_disagreement_bound
import Theorems.hex_0d.hex_b5.Thm_FoundationsML_ModelSelection_excess_error_eq_bayes_score_indicator_diff
import Theorems.hex_c9.hex_cf.Thm_FoundationsML_ModelSelection_bayes_score_indicator_diff_eq_abs

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (B κ : ℝ) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (htsy : ∀ t > 0, DX.real {x | |2 * η x - 1| ≤ t} ≤ B * t ^ κ)
    (h : X → ℝ) (hh_meas : Measurable h) :
    DX.real {x | (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)} ≤
      (1 + B) * (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)) ^ (κ / (κ + 1)) := by
  have key := tsybakov_noise_disagreement_bound DX η hη_meas hη B κ htsy h hh_meas
  have hE0 : 0 ≤ ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) := by
    rw [excess_error_eq_bayes_score_indicator_diff DX η hη_meas hη h hh_meas]
    apply integral_nonneg
    intro x
    simp only
    rw [mul_assoc, bayes_score_indicator_diff_eq_abs]
    have : (0 : ℝ) ≤ (if (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)
      then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    positivity
  set E := ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) with hE
  set P := DX.real {x | (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)} with hP
  have hP1 : P ≤ 1 := by rw [hP]; exact measureReal_le_one
  have hk1 : 0 < κ + 1 := by linarith
  clear_value E P
  rcases hE0.lt_or_eq with hpos | hzero
  · set t := E ^ (1 / (κ + 1)) with ht
    have htpos : 0 < t := Real.rpow_pos_of_pos hpos _
    have h1 : t ^ κ = E ^ (κ / (κ + 1)) := by
      rw [ht, ← Real.rpow_mul hpos.le]; congr 1; field_simp
    have h2 : E / t = E ^ (κ / (κ + 1)) := by
      rw [ht, div_eq_iff htpos.ne', ← Real.rpow_add hpos]
      conv_lhs => rw [← Real.rpow_one E]
      congr 1; field_simp
    have := key t htpos
    rw [h1, h2] at this
    linarith
  · subst hzero
    rcases hκ.lt_or_eq with hkpos | hkzero
    · rw [Real.zero_rpow (div_pos hkpos hk1).ne', mul_zero]
      by_contra hcon
      push Not at hcon
      have hB1 : 0 < B + 1 := by linarith
      obtain ⟨t, htpos, htsmall⟩ : ∃ t > 0, (B + 1) * t ^ κ < P := by
        have hcont : Filter.Tendsto (fun t : ℝ => (B + 1) * t ^ κ) (nhdsWithin 0 (Set.Ioi 0))
            (nhds ((B + 1) * 0 ^ κ)) := by
          apply Filter.Tendsto.const_mul
          exact ((Real.continuousAt_rpow_const 0 κ (Or.inr hkpos.le)).tendsto).mono_left
            nhdsWithin_le_nhds
        rw [Real.zero_rpow hkpos.ne', mul_zero] at hcont
        have hev := (hcont.eventually (gt_mem_nhds hcon)).and self_mem_nhdsWithin
        obtain ⟨t, h1, h2⟩ := hev.exists
        exact ⟨t, h2, h1⟩
      have := key t htpos
      rw [zero_div, zero_add] at this
      have : B * t ^ κ ≤ (B + 1) * t ^ κ := by
        have : 0 ≤ t ^ κ := Real.rpow_nonneg htpos.le _
        nlinarith
      linarith
    · subst hkzero
      simp only [zero_div, Real.rpow_zero, mul_one]
      linarith
