-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T36_critical_km1_1_global_half_sos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:07:36.545423+00:00
-- url     : https://prove2.me/submissions/e8a6fa71-e6fe-4e41-adc2-8889131c93f8

import Mathlib

theorem solution (s y : Int) :
    ((s + 1) * (s + 1)) * ((y + 2) * (y + 2)) - 2 * (s * y) * (4 * s + y + 6) =
    (s * y - 2 * s - 2) * (s * y - 2 * s - 2) + y * y + 4 * y := by ring
