-- Prove2me | solution 1 for QuantumBiologicalClocks.mul_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:08:06.548494+00:00
-- url     : https://prove2.me/submissions/469ea470-bfe8-482a-9366-ffa6582a1762

import Mathlib.Tactic.Ring
theorem solution (x y : Int) :
    (x + y) * (x + y) = x * x + 2 * x * y + y * y := by ring
