-- Prove2me | solution 1 for QuantumCRNT.T33_L2_bloch_pythagorean_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:41:13.291077+00:00
-- url     : https://prove2.me/submissions/470ab921-638b-493f-a410-3a8f54d40906

import Mathlib.Tactic.Ring

theorem solution (k Om g : Int) :
    (g + 3 * k) * (g + 3 * k) + (16 * (Om * Om) - (g - k) * (g - k)) =
    8 * (2 * (Om * Om) + k * g + k * k) := by ring
