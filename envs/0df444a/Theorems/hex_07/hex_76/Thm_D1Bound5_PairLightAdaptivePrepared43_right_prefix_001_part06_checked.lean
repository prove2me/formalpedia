-- Prove2me | Theorems.hex_07.hex_76.Thm_D1Bound5_PairLightAdaptivePrepared43_right_prefix_001_part06_checked
-- name    : D1Bound5.PairLightAdaptivePrepared43.right_prefix_001_part06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:16:36.143616+00:00
-- url     : https://prove2.me/theorems/07761fe0-055d-46ca-8b46-1691690e9357
-- title:
--   Selected-floor prefix certificate for prepared pair 43, right list, part 6
-- statement:
--   For prepared pair 43, right list, part 6, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 3, and the sieve is `PairLightPrepared43.sieve`. Original heads 164 through 175, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight43_001Part06.lean, lines 9-14, SHA-256 75e2b2c146ef73f831ce4b06b998083e73a3cfa052adf1d119077905cae34baa. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0b.hex_92.Def_D1Bound5_SmallPairLightData43Left_Definitions_001
import Definitions.hex_9f.hex_24.Def_D1Bound5_SmallPairLightData43Right_Definitions_002
import Definitions.hex_ac.hex_aa.Def_D1Bound5_SmallPairLightData43Right_Definitions_003

section
namespace D1Bound5.PairLightAdaptivePrepared43
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared43.right_prefix_001_part06_checked :
    pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 12
      (PairLightPrepared43.rightCached.drop 164)
      (PairLightPrepared43.rightRows.drop 164) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared43
end
