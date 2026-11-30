-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.min_run_is_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:39:28.118591+00:00
-- url     : https://prove2.me/submissions/81785707-cf6c-4c1e-8cf8-b3c117d9e67e

import Mathlib

set_option autoImplicit false

theorem solution (J : ℕ) (z : Fin J → ℤ) (count : ℤ) (hz : ∀ j, count ≤ z j)
    (hex : ∃ j, z j = count) :
    IsLeast (Set.range z) count := by
  refine ⟨?_, ?_⟩
  · obtain ⟨j, hj⟩ := hex; exact ⟨j, hj⟩
  · rintro _ ⟨j, rfl⟩; exact hz j
