-- Prove2me | solution 1 for NNReal.add_sub_two_mul_min_eq_max
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:37:03.929942+00:00
-- url     : https://prove2.me/submissions/d1aee964-b3d7-4ac4-bb35-c621039091a5

import Mathlib.Data.NNReal.Basic



open NNReal

set_option autoImplicit false

theorem solution (s t : ℝ≥0) : s + t - 2 * min s t = max (s - t) (t - s) := by
  rcases le_total s t with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, max_eq_right (zero_le : (0 : ℝ≥0) ≤ t - s), two_mul,
        add_tsub_add_eq_tsub_left]
  · rw [min_eq_right h, tsub_eq_zero_of_le h, max_eq_left (zero_le : (0 : ℝ≥0) ≤ s - t), two_mul,
        add_tsub_add_eq_tsub_right]

