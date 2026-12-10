-- Prove2me | solution 1 for BrauerEPRMatching.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:49:54.691497+00:00
-- url     : https://prove2.me/submissions/3f9975dc-e597-40a8-9297-e625a3601f69

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (x : Int) : 0 ≤ x * x := by nlinarith [sq_nonneg x]
