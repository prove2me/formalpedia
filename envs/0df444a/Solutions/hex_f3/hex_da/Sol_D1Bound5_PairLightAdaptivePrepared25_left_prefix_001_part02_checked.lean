-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared25.left_prefix_001_part02_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:55:31.135311+00:00
-- url     : https://prove2.me/submissions/f06c7ef8-80af-4bc7-9ec9-ef67be120da7

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d3.hex_81.Def_D1Bound5_SmallPairLightAdaptiveData25_Definitions
import Definitions.hex_34.hex_78.Def_D1Bound5_SmallPairLightData25Left_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared25
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 210 through 274, each compared with its entire remaining tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared25.sieve 65
      (leftCached001.drop 84) (leftRows001.drop 84) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared25
end
