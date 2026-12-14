-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared43.right_prefix_001_part08_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:37.101608+00:00
-- url     : https://prove2.me/submissions/db283f93-34e5-4e4d-bb72-8cd81c71abc1

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0b.hex_92.Def_D1Bound5_SmallPairLightData43Left_Definitions_001
import Definitions.hex_9f.hex_24.Def_D1Bound5_SmallPairLightData43Right_Definitions_002
import Definitions.hex_ac.hex_aa.Def_D1Bound5_SmallPairLightData43Right_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 12
      (PairLightPrepared43.rightCached.drop 188)
      (PairLightPrepared43.rightRows.drop 188) = true := by
  first | rfl | decide
