-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared39.right_prefix_002_direct_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:16.954883+00:00
-- url     : https://prove2.me/submissions/399d017a-5416-4ce7-9826-38e7433368b8

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0c.hex_c3.Def_D1Bound5_SmallPairLightData39RightCached_Definitions
import Definitions.hex_5e.hex_1f.Def_D1Bound5_SmallPairLightData39RightRows_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 220
      (PairLightPrepared39.rightCached.drop 236) (PairLightPrepared39.rightRows.drop 236) = true := by
  first | rfl | decide
