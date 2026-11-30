-- Prove2me | Theorems.hex_1c.hex_9f.Thm_D1Bound5_PairLightAdaptivePrepared3_right_prefix_001_part06_checked
-- name    : D1Bound5.PairLightAdaptivePrepared3.right_prefix_001_part06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:06:25.962338+00:00
-- url     : https://prove2.me/theorems/1c9fdf94-9ca3-414b-935a-462743bbf664
-- title:
--   Selected-floor prefix certificate for prepared pair 3, right list, part 6
-- statement:
--   For prepared pair 3, right list, part 6, the selected-floor certificate succeeds for at most `24` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared3.sieve`. Original heads 255 through 278, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight3_001Part06.lean, lines 10-15, SHA-256 278d441e620ac3a835d4f1d658f1a36b1cc984b8785890c5d450d18bf4d91460. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightAdaptivePrepared3.right_prefix_001_part06_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared3.sieve 24
      (PairLightPrepared3.rightCached.drop 255)
      (PairLightPrepared3.rightRows.drop 255) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared3
end
