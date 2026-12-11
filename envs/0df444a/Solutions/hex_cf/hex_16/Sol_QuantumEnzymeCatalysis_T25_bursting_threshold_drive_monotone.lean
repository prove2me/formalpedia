-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T25_bursting_threshold_drive_monotone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:00:57.716043+00:00
-- url     : https://prove2.me/submissions/a3629fc0-94b0-4f66-b9d4-527ff481e930

import Mathlib

theorem solution (A d y1 y2 : Int) (hA : 1 ≤ A) (hy : y1 < y2) :
    A * (A * A + A * y1 + d * d) < A * (A * A + A * y2 + d * d) := by
  have h : A * A * y1 < A * A * y2 := mul_lt_mul_of_pos_left hy (by nlinarith)
  have hA0 : 0 < A := by omega
  have : A * (A * A + A * y1 + d * d) = A * (A * A + d * d) + A * A * y1 := by ring
  have h2 : A * (A * A + A * y2 + d * d) = A * (A * A + d * d) + A * A * y2 := by ring
  rw [this, h2]; linarith
