-- Prove2me | solution 1 for QuantumImmunology.T30_mimicry_peak_stationarity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:24:38.681181+00:00
-- url     : https://prove2.me/submissions/4f9a2847-e9e4-462b-8484-2d0e9d4e3137

import Mathlib.Tactic

theorem solution (r x S : Int) :
    ((S - r) * (S - r) + 4 * (r * (S - x)) = S * (S + r) - 2 * (r * x)) ↔ (2 * (r * x) = r * (S + r)) := by
  constructor <;> intro h <;> nlinarith [h]
