-- Prove2me | solution 1 for QuantumIonChannels.T25_enaqt_gating_derivative_sign
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:19:12.761257+00:00
-- url     : https://prove2.me/submissions/c3b68ba1-846f-4fe2-8b0a-8817e3a502b5

import Mathlib

theorem solution (A y V : Int) :
    (A * A + A * y + V * V) - A * (2 * A + y) = V * V - A * A := by
  ring
