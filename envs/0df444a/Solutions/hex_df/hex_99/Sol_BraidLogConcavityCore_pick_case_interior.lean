-- Prove2me | solution 1 for BraidLogConcavityCore.pick_case_interior
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:05:45.105399+00:00
-- url     : https://prove2.me/submissions/f64b5e8d-0eec-4d08-88fa-2e9edf73ed74

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (k ak g1 g2 : Int) (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2) :
    k * ak ≤ (k - 1) * ak + ak + g1 + g2 + 2 := by
  rw [Int.sub_mul, Int.one_mul]; omega
