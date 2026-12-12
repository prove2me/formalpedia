-- Prove2me | solution 1 for StabilizerExtentGeometry.dicke_k6_strictly_beats_k33_and_k7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:05:33.442972+00:00
-- url     : https://prove2.me/submissions/2e4e84ad-1d55-4078-9c3a-ee8d6ae6a5a7

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution :
    8 * (6 * 5) * (6 * 5) = 225 * 2 ^ 5 ∧
    81 * 2 < 225 ∧
    441 < 225 * 2 := by
  decide
