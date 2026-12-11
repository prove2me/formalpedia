-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm07_KN_universal_slope_derivation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:36:06.535376+00:00
-- url     : https://prove2.me/submissions/081152bf-6d4d-4b7d-8bfd-40fd7193ad75

import Mathlib

theorem solution (N : Int) :
    (N + 2) + N * (N - 1) = N * N + 2 := by ring
