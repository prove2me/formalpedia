-- Prove2me | solution 1 for CoadjointFlagSync.real_flag_c5_mode_3pi5_stable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:41:54.890979+00:00
-- url     : https://prove2.me/submissions/98547b45-c156-43a5-b26f-efce79f872bd

import Mathlib

theorem solution (D g : Int) (hD : 0 < D) (hg : 0 ≤ g) :
    0 < 5 * (D * D) + 20 * (D * g) + 20 * (g * g)
      ∧ 0 < D * D
      ∧ 0 ≤ 5 * g * (D + g) * ((D + 2 * g) * (D + 2 * g)) := by
  have hDD : 0 < D * D := mul_pos hD hD
  have hDg : 0 ≤ D * g := mul_nonneg hD.le hg
  have hgg : 0 ≤ g * g := mul_nonneg hg hg
  refine ⟨by nlinarith, hDD, ?_⟩
  have : 0 ≤ 5 * g * (D + g) := by positivity
  exact mul_nonneg this (mul_self_nonneg _)
