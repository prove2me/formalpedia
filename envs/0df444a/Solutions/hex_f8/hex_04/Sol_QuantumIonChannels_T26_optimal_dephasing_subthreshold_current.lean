-- Prove2me | solution 1 for QuantumIonChannels.T26_optimal_dephasing_subthreshold_current
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:19:34.291335+00:00
-- url     : https://prove2.me/submissions/fc388c99-7bd0-47fb-8606-345e29025466

import Mathlib

theorem solution (A y Vabs : Int) :
    Vabs * (A * A + A * y + Vabs * Vabs) - A * (2 * (Vabs * Vabs) + Vabs * y)
    = Vabs * ((A - Vabs) * (A - Vabs)) := by
  ring
