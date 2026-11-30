-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared3.right_prefix_002_part04_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:38:49.870003+00:00
-- url     : https://prove2.me/submissions/eca23673-00f4-48e8-ae8d-7e1a4dec9fd3

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_48.hex_99.Def_D1Bound5_SmallPairLightData3Left_Definitions_001
import Definitions.hex_3a.hex_2f.Def_D1Bound5_SmallPairLightData3RightCached_Definitions
import Definitions.hex_88.hex_6d.Def_D1Bound5_SmallPairLightData3RightRows_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 402 through 413, each checked against its complete tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared3.sieve 12
      (PairLightPrepared3.rightCached.drop 402)
      (PairLightPrepared3.rightRows.drop 402) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared3
end
