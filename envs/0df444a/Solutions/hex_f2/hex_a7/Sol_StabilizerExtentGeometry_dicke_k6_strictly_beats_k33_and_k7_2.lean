-- Prove2me | solution 2 for StabilizerExtentGeometry.dicke_k6_strictly_beats_k33_and_k7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:06:35.441284+00:00
-- url     : https://prove2.me/submissions/cba07a42-dab1-49f4-b646-be38e9b5fdec

import Mathlib.Tactic

theorem solution :
    8 * (6 * 5) * (6 * 5) = 225 * 2 ^ 5 ∧
    81 * 2 < 225 ∧
    441 < 225 * 2 := by
  norm_num
