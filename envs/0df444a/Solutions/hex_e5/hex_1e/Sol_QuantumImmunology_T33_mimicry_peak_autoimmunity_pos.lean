-- Prove2me | solution 1 for QuantumImmunology.T33_mimicry_peak_autoimmunity_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:29:50.49656+00:00
-- url     : https://prove2.me/submissions/28f99f11-0624-4a25-9c4f-945a09a79be6

import Mathlib.Tactic
theorem solution (r S : Int) (hr : 0 < r) (_hlt : r < S) :
    S * S - r * r < S * S := by nlinarith
