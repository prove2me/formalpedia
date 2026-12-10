-- Prove2me | solution 1 for F140GrassmannPolarSNF.dual_q4q_unit_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:38:06.053478+00:00
-- url     : https://prove2.me/submissions/40e8ea5b-a1b2-4163-9c39-66f84583e971

import Mathlib.Tactic

theorem solution (q : Int) :
    2 * (q * q + 1) + q * (q - 1) * (q - 1) = q * (q * q + 1) + 2 := by
  ring
