-- Prove2me | solution 1 for QuantumSynapticPlasticity.T34_regime_ii_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:07:05.67241+00:00
-- url     : https://prove2.me/submissions/2ba20d57-d688-4e2f-9562-85f38be3c9f3

import Mathlib.Tactic

theorem solution (a2 u2 : Int) :
    (4 * (a2 * a2) + 4 * (u2 * a2)) - (8 * (u2 * a2) - u2 * u2) =
      (2 * a2 - u2) * (2 * a2 - u2) := by ring
