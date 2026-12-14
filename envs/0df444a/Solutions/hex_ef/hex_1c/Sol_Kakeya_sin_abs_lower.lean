-- Prove2me | solution 1 for Kakeya.sin_abs_lower
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:02:47.363909+00:00
-- url     : https://prove2.me/submissions/dfa30981-118d-4bcc-bc44-d116fce23a24

import Mathlib
import Theorems.hex_73.hex_7c.Thm_Kakeya_abs_sin_pi_div_lower

open MeasureTheory Set

namespace Kakeya




end Kakeya


open MeasureTheory Set

open Kakeya



lemma solution {N : ℕ} (hN : 0 < N) {m : ℝ} (hm : |m| ≤ N) :
    2 * min |m| (N - |m|) / N ≤ |Real.sin (Real.pi * m / N)| := by
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsin_nn : ∀ y : ℝ, 0 ≤ y → y ≤ N → 0 ≤ Real.sin (Real.pi * y / N) := by
    intro y hy0 hyN
    refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
    · positivity
    · rw [div_le_iff₀ hN']; nlinarith [Real.pi_pos, hyN]
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ N →
      2 * min y (N - y) / N ≤ |Real.sin (Real.pi * y / N)| := by
    intro y hy0 hyN
    have h := abs_sin_pi_div_lower hN hy0 hyN
    rw [abs_of_nonneg (hsin_nn y hy0 hyN)]
    exact h
  by_cases hm0 : 0 ≤ m
  · rw [abs_of_nonneg hm0]
    exact key m hm0 (abs_le.mp hm).2
  · rw [not_le] at hm0
    have hneg : 0 ≤ -m := by linarith
    have hnegN : -m ≤ N := by linarith [(abs_le.mp hm).1]
    have habs : |m| = |-m| := by rw [abs_neg]
    have hsin : |Real.sin (Real.pi * m / N)| = |Real.sin (Real.pi * (-m) / N)| := by
      rw [show Real.pi * m / N = -(Real.pi * (-m) / N) by ring, Real.sin_neg, abs_neg]
    rw [habs, hsin, abs_of_nonneg hneg]
    exact key (-m) hneg hnegN
