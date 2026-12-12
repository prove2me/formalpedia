-- Prove2me | solution 1 for D4Oa4IsotropicCloverAndTopology.thm01_clover_counts_and_bivector_gram
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:38:22.630054+00:00
-- url     : https://prove2.me/submissions/8e525de6-87f6-4a91-aad7-a6fe3d449d43

import Definitions.hex_b4.hex_6f.Def_D4Oa4IsotropicCloverAndTopology_93TV2F

set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000
open D4Oa4IsotropicCloverAndTopology

theorem solution : checkThm01 = true := by
  decide
