-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared45.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.278982+00:00
-- url     : https://prove2.me/submissions/dd96b2fa-57f1-432e-b270-114b139ded58

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_1f.hex_a0.Def_D1Bound5_SmallPairLightData45_Definitions_003
import Definitions.hex_af.hex_17.Def_D1Bound5_SmallPairLightData45_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared45.rightCached.map Prod.fst = PairLightPrepared45.rightVertices) = true := by
  first | rfl | decide
