-- Prove2me | solution 1 for QuantumSchrijver.thm_am_ge_gm_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:45:43.820734+00:00
-- url     : https://prove2.me/submissions/6f900d38-943e-4c4f-a8a7-4275ead2494a

import Mathlib.Tactic
set_option autoImplicit false

theorem solution (a b : Int) :
    4 * (a * b) ≤ (a + b) * (a + b) := by nlinarith [sq_nonneg (a - b)]
