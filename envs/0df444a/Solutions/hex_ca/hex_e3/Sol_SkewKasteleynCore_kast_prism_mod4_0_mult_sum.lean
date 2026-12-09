-- Prove2me | solution 1 for SkewKasteleynCore.kast_prism_mod4_0_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:10:42.708279+00:00
-- url     : https://prove2.me/submissions/340d6b2b-b6ff-43b1-a327-40265440a09a

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (r : Nat) (hr : 1 ≤ r) :
    (8 * r - 4) + 4 = 2 * (4 * r) := by
  omega
