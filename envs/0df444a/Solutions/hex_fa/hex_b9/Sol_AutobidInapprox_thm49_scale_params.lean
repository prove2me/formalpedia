-- Prove2me | solution 1 for AutobidInapprox.thm49_scale_params
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:38:30.22819+00:00
-- url     : https://prove2.me/submissions/f63143ff-9ed5-4829-a550-4952a2e5112c

import Mathlib

theorem solution (ε : ℝ) (d nS nC : ℕ) (hε : 0 < ε) (hd : 1 ≤ d) (hS : 1 ≤ nS)
    (hC : 1 ≤ nC) :
    (ε * nC / (d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε))) *
        (d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε)) = ε * nC ∧
      1 - 2 * d / (2 * d / ε) = 1 - ε ∧
      (1 + ε) / (1 / ε) = ε * (1 + ε) ∧
      0 < min (ε ^ 2) ((ε * nC / (d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε))) * (1 / ε)) ∧
      min (ε ^ 2) ((ε * nC / (d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε))) * (1 / ε)) ≤ ε ^ 2 ∧
      min (ε ^ 2) ((ε * nC / (d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε))) * (1 / ε)) ≤
        (ε * nC / (d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε))) * (1 / ε) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hSR : (1 : ℝ) ≤ nS := by exact_mod_cast hS
  have hCR : (1 : ℝ) ≤ nC := by exact_mod_cast hC
  set D : ℝ := d * (nS * (1 / ε) + (2 * d / ε) * (1 / ε) * (nS - 1) / ε) with hD
  have hD0 : 0 < D := by
    have h1 : 0 < (nS : ℝ) * (1 / ε) := by positivity
    have h2 : 0 ≤ (2 * d / ε) * (1 / ε) * ((nS : ℝ) - 1) / ε := by
      have : (0 : ℝ) ≤ (nS : ℝ) - 1 := by linarith
      positivity
    have : (0 : ℝ) < d := by linarith
    rw [hD]; positivity
  have hη : 0 < ε * nC / D * (1 / ε) := by
    have : (0 : ℝ) < nC := by linarith
    positivity
  refine ⟨?_, ?_, ?_, ?_, min_le_left _ _, min_le_right _ _⟩
  · field_simp
  · have : (0 : ℝ) < d := by linarith
    field_simp
  · field_simp
  · exact lt_min (by positivity) hη

