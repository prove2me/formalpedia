-- Prove2me | solution 1 for CoadjointFlagSync.real_flag_c5_mode_pi_stable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:41:56.326485+00:00
-- url     : https://prove2.me/submissions/b575e899-749c-4d47-94f2-f5166e57d019

import Mathlib

theorem solution (D g : Int) (hD : 0 < D) (hg : 0 ≤ g) :
    0 < 5 * (D * D) + 20 * (D * g + g * g)
      ∧ 0 < 3 * (D * D) + 4 * (D * g + g * g)
      ∧ 0 ≤ 5 * g * (D + g) * (D * D + 12 * (D * g + g * g))
      ∧ 0 ≤ 5 * g * (D + g) * (D * D + 4 * (D * g + g * g)) := by
  have hDD : 0 < D * D := mul_pos hD hD
  have hDg : 0 ≤ D * g := mul_nonneg hD.le hg
  have hgg : 0 ≤ g * g := mul_nonneg hg hg
  have hs : 0 ≤ 5 * g * (D + g) := by positivity
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · exact mul_nonneg hs (by nlinarith)
  · exact mul_nonneg hs (by nlinarith)
