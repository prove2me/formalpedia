-- Prove2me | solution 2 for Airr_911T00.hyp_path_odd_d_distance_erasure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:50:30.630015+00:00
-- url     : https://prove2.me/submissions/c572699e-54f0-4ace-a63e-b1c670500bcf

import Mathlib.Tactic
theorem solution (d j z : Int) (hd : d % 2 = 1) :
    ((d - 2 * j) * z ≠ -2 ∨ (z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1)) ∧
    ((1 + d - 2 * j) * z ≠ -1) := by
  constructor
  · by_cases h : (d - 2 * j) * z = -2
    · right
      obtain ⟨m, hm⟩ : ∃ m, d - 2 * j = 2 * m + 1 := ⟨(d - 2 * j - 1) / 2, by omega⟩
      rw [hm] at h
      refine ⟨?_, ?_, ?_⟩ <;> intro hz <;> subst hz <;> omega
    · left; exact h
  · obtain ⟨m, hm⟩ : ∃ m, 1 + d - 2 * j = 2 * m := ⟨(1 + d - 2 * j) / 2, by omega⟩
    rw [hm]; intro h
    have : 2 * (m * z) = -1 := by linarith
    omega
