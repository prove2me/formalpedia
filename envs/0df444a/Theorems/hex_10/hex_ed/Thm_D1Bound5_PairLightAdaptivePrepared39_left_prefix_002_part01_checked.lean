-- Prove2me | Theorems.hex_10.hex_ed.Thm_D1Bound5_PairLightAdaptivePrepared39_left_prefix_002_part01_checked
-- name    : D1Bound5.PairLightAdaptivePrepared39.left_prefix_002_part01_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:23:02.339559+00:00
-- url     : https://prove2.me/theorems/10ed998c-85ec-42fa-93f7-0949191223bb
-- title:
--   Selected-floor prefix certificate for prepared pair 39, left list, part 1
-- statement:
--   For prepared pair 39, left list, part 1, the selected-floor certificate succeeds for at most `24` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 2, and the sieve is `PairLightPrepared39.sieve`. Original heads 257 through 280, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft39_002Part01.lean, lines 11-16, SHA-256 7cc2361ebd38d86edfd57343a4b6cdb0217ac2bc1253fa6c42588dc60dc0ef08. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_73.hex_d5.Def_D1Bound5_SmallPairLightData39LeftCached_Definitions
import Definitions.hex_00.hex_5a.Def_D1Bound5_SmallPairLightData39LeftRows_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared39
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared39.left_prefix_002_part01_checked :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 24
      (PairLightPrepared39.leftCached.drop 257)
      (PairLightPrepared39.leftRows.drop 257) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared39
end
