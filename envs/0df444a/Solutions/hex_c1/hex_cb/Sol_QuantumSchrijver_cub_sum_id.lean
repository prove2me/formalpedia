-- Prove2me | solution 1 for QuantumSchrijver.cub_sum_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:41:52.138579+00:00
-- url     : https://prove2.me/submissions/9b6b0ce7-f9f5-4238-a749-b12f6d3b60ea

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution (a b c : Int) :
    (a + b + c) * (a + b + c) * (a + b + c) =
      a * (a * a) + b * (b * b) + c * (c * c) +
      3 * (a + b + c) * (a * b + b * c + c * a) - 3 * (a * (b * c)) := by
  ring
