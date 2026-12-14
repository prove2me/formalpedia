-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared3.left_prefix_001_direct_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:33.357426+00:00
-- url     : https://prove2.me/submissions/812d30ca-20a7-46a9-bff7-4fd522e925ed

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_36.hex_37.Def_D1Bound5_SmallPairLightData3LeftRows_Definitions
import Definitions.hex_48.hex_99.Def_D1Bound5_SmallPairLightData3Left_Definitions_001
import Definitions.hex_56.hex_8f.Def_D1Bound5_SmallPairLightData3Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared3.sieve 199
      (PairLightPrepared3.leftCached.drop 112) (PairLightPrepared3.leftRows.drop 112) = true := by
  first | rfl | decide
