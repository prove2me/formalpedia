-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared7.left_prefix_000_part08_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:36.024459+00:00
-- url     : https://prove2.me/submissions/6f9a1cf0-e7e9-4969-b1bd-9f34f80ef915

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_03.hex_6a.Def_D1Bound5_SmallPairLightData7LeftCached_Definitions
import Definitions.hex_de.hex_a9.Def_D1Bound5_SmallPairLightData7LeftRows_Definitions
import Definitions.hex_8c.hex_da.Def_D1Bound5_SmallPairLightData7Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared7.sieve 9
      (PairLightPrepared7.leftCached.drop 96)
      (PairLightPrepared7.leftRows.drop 96) = true := by
  first | rfl | decide
