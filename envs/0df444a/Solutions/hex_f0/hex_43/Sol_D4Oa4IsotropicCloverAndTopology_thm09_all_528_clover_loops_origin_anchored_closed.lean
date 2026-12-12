-- Prove2me | solution 1 for D4Oa4IsotropicCloverAndTopology.thm09_all_528_clover_loops_origin_anchored_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:41:29.621391+00:00
-- url     : https://prove2.me/submissions/c2b02715-f51d-4e14-ac37-6cb15660e908

import Definitions.hex_b4.hex_6f.Def_D4Oa4IsotropicCloverAndTopology_93TV2F

set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000
open D4Oa4IsotropicCloverAndTopology

theorem solution : checkThm09 = true := by
  decide
