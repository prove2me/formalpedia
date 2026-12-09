-- Prove2me | solution 1 for SkewKasteleynCore.even_grid_involution_sign
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:08:15.736049+00:00
-- url     : https://prove2.me/submissions/b2abc252-99ac-402f-a081-401f60fc4d65

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (k : Nat) (hk : 1 ≤ k) :
    (2 * k - 1) % 2 = 1 := by
  omega
