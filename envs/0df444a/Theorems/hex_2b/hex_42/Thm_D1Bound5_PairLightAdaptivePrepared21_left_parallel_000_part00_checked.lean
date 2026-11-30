-- Prove2me | Theorems.hex_2b.hex_42.Thm_D1Bound5_PairLightAdaptivePrepared21_left_parallel_000_part00_checked
-- name    : D1Bound5.PairLightAdaptivePrepared21.left_parallel_000_part00_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:26:50.383974+00:00
-- url     : https://prove2.me/theorems/2b428b27-a068-4cf4-aee1-1ad1698e166b
-- title:
--   Selected-floor prefix certificate for prepared pair 21, left list, part 0
-- statement:
--   For prepared pair 21, left list, part 0, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared21.sieve`. Original heads 0 through 11, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelLeft21_000Part00.lean, lines 10-14, SHA-256 ee82545b44237115a65205932403832bc0d9224f40f8ac337a78b5f8646ff278. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0f.hex_83.Def_D1Bound5_SmallPairLightData21LeftCached_Definitions
import Definitions.hex_e3.hex_96.Def_D1Bound5_SmallPairLightData21LeftRows_Definitions
import Definitions.hex_27.hex_a5.Def_D1Bound5_SmallPairLightData21Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared21.left_parallel_000_part00_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 12
      (PairLightPrepared21.leftCached.drop 0) (PairLightPrepared21.leftRows.drop 0) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared21
end
