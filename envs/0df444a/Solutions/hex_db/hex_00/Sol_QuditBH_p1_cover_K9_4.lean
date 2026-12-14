-- Prove2me | solution 4 for QuditBH.p1_cover_K9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:13.33868+00:00
-- url     : https://prove2.me/submissions/94299386-2a8a-490f-b0f5-27bb8f43fa07

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8),
                 (0, 1), (3, 1), (6, 1)]
    gens.length = 12 ∧ coversAll 9 gens = true := by
  first | rfl | decide
