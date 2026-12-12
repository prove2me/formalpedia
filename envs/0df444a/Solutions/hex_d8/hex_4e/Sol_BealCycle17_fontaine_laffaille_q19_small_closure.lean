-- Prove2me | solution 1 for BealCycle17.fontaine_laffaille_q19_small_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:20:33.191673+00:00
-- url     : https://prove2.me/submissions/e1358a20-f41e-4f2d-8de1-97aad2faa7fb

import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17

theorem solution :
    Q19Small.length = 9 ∧ checkFLQ19Small = true := by
  decide
