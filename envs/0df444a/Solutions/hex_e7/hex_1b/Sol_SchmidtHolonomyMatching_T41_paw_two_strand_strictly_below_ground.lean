-- Prove2me | solution 1 for SchmidtHolonomyMatching.T41_paw_two_strand_strictly_below_ground
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:34:57.807343+00:00
-- url     : https://prove2.me/submissions/8c713107-9c17-45bd-be3f-9a9018365c47

import Mathlib
theorem solution (d : Int) (hd : 2 ≤ d) :
    (5 - d) * (5 - d) < d * d - 2 * d + 17 := by
  nlinarith
