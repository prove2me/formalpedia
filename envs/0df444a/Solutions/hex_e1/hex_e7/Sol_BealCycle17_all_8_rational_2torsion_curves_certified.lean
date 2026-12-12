-- Prove2me | solution 1 for BealCycle17.all_8_rational_2torsion_curves_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:21:22.44154+00:00
-- url     : https://prove2.me/submissions/734a451c-5b97-4e1f-b54f-c0f0a7844377

import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17

theorem solution :
    isRat2Tor 0 (-1) 0 (-4) 4 1 0 = true ∧    -- 24a1
    isRat2Tor 0 0 0 0 1 (-1) 0 = true ∧       -- 36a1
    isRat2Tor 0 0 0 6 (-7) 1 0 = true ∧       -- 72a1
    isRat2Tor 0 1 0 (-2) 0 0 0 = true ∧       -- 96a1
    isRat2Tor 0 (-1) 0 (-33) 62 2 0 = true ∧  -- 100a1
    isRat2Tor 0 1 0 (-3) (-2) (-2) 0 = true ∧ -- 200b1
    isRat2Tor 0 0 0 3 0 0 0 = true ∧          -- 288a1
    isRat2Tor 0 0 0 27 0 0 0 = true := by     -- 288e1
  decide
