-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared3.left_prefix_002_part00_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:55:01.812879+00:00
-- url     : https://prove2.me/submissions/3bf5e501-8238-4d6c-bb44-1ed541d7bf6e

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_36.hex_37.Def_D1Bound5_SmallPairLightData3LeftRows_Definitions
import Definitions.hex_48.hex_99.Def_D1Bound5_SmallPairLightData3Left_Definitions_001
import Definitions.hex_56.hex_8f.Def_D1Bound5_SmallPairLightData3Left_Definitions_002

section
namespace D1Bound5.PairLightAdaptivePrepared3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 311 through 334, each checked against its complete tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared3.sieve 24
      (PairLightPrepared3.leftCached.drop 311)
      (PairLightPrepared3.leftRows.drop 311) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared3
end
