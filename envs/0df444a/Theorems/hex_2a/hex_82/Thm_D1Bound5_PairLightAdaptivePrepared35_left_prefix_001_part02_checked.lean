-- Prove2me | Theorems.hex_2a.hex_82.Thm_D1Bound5_PairLightAdaptivePrepared35_left_prefix_001_part02_checked
-- name    : D1Bound5.PairLightAdaptivePrepared35.left_prefix_001_part02_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:11:31.660284+00:00
-- url     : https://prove2.me/theorems/2a827248-3edf-4d78-93cc-d2d31594707d
-- title:
--   Selected-floor prefix certificate for prepared pair 35, left list, part 2
-- statement:
--   For prepared pair 35, left list, part 2, the selected-floor certificate succeeds for at most `129` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 2, and the sieve is `PairLightPrepared35.sieve`. Original heads 240 through 368; each retains its entire original tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft35_001Part02.lean, lines 7-11, SHA-256 f71e73c60f318ef68ad530f96bea026968cd22149da815fcba7a03adf2831404. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_47.hex_e4.Def_D1Bound5_SmallPairLightAdaptiveData35_Definitions
import Definitions.hex_7f.hex_30.Def_D1Bound5_SmallPairLightData35Left_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared35
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared35.left_prefix_001_part02_checked :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared35.sieve 129
      (leftCached001.drop 108) (leftRows001.drop 108) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared35
end
