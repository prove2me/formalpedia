-- Prove2me | Theorems.hex_37.hex_4c.Thm_D1Bound5_PairLightAdaptivePrepared24_left_prefix_002_part00_checked
-- name    : D1Bound5.PairLightAdaptivePrepared24.left_prefix_002_part00_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:03:04.012629+00:00
-- url     : https://prove2.me/theorems/374c4098-a21a-4efc-a505-20d5dde892b5
-- title:
--   Selected-floor prefix certificate for prepared pair 24, left list, part 0
-- statement:
--   For prepared pair 24, left list, part 0, the selected-floor certificate succeeds for at most `24` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared24.sieve`. Original heads 248 through 271, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft24_002Part00.lean, lines 11-16, SHA-256 eb5aba0b6d5851d11479723aed17c6c2187e33f16bb2142cfb2689d6feab67d0. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_99.hex_26.Def_D1Bound5_SmallPairLightData24LeftCached_Definitions
import Definitions.hex_f5.hex_d4.Def_D1Bound5_SmallPairLightData24LeftRows_Definitions
import Definitions.hex_3a.hex_4d.Def_D1Bound5_SmallPairLightData24Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared24
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared24.left_prefix_002_part00_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 24
      (PairLightPrepared24.leftCached.drop 248)
      (PairLightPrepared24.leftRows.drop 248) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared24
end
