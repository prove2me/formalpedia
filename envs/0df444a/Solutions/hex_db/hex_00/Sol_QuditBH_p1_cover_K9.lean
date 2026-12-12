-- Prove2me | solution 1 for QuditBH.p1_cover_K9
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:08.431293+00:00
-- url     : https://prove2.me/submissions/294eaff5-2dd4-413d-8bc9-c095a9ea1076

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8),
                 (0, 1), (3, 1), (6, 1)]
    gens.length = 12 ∧ coversAll 9 gens = true := by
  decide +kernel
