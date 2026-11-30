-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.prime_collision_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:04:57.673154+00:00
-- url     : https://prove2.me/submissions/25bd3442-50d2-49df-9f95-62cb2b234848

import Mathlib

set_option autoImplicit false

theorem solution (n δ κ P : ℝ) (hn : 1 < n)
    (hP : P ≤ κ * Real.log n / (n ^ (2 - δ) * Real.log n ^ 3)) :
    P ≤ κ / (n ^ (2 - δ) * Real.log n ^ 2) := by
  have hl : 0 < Real.log n := Real.log_pos hn
  have hnd : 0 < n ^ (2 - δ) := Real.rpow_pos_of_pos (by linarith) _
  have : κ * Real.log n / (n ^ (2 - δ) * Real.log n ^ 3) = κ / (n ^ (2 - δ) * Real.log n ^ 2) := by
    field_simp
  linarith
