-- Prove2me | Theorems.hex_24.hex_eb.Thm_D1Bound5_PairLightAdaptivePrepared23_left_parallel_002_part16_checked
-- name    : D1Bound5.PairLightAdaptivePrepared23.left_parallel_002_part16_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:05:39.771988+00:00
-- url     : https://prove2.me/theorems/24eb01fa-af49-4194-abbd-2dff553b312d
-- title:
--   Selected-floor prefix certificate for prepared pair 23, left list, part 16
-- statement:
--   For prepared pair 23, left list, part 16, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared23.sieve`. Original heads 404 through 415, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelLeft23_002Part16.lean, lines 10-14, SHA-256 1eaf922c55c1ab8207599f9137d809572fd6623208f5eceb8022f875ae08ab43. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_b8.hex_c2.Def_D1Bound5_SmallPairLightData23LeftCached_Definitions
import Definitions.hex_34.hex_c7.Def_D1Bound5_SmallPairLightData23LeftRows_Definitions
import Definitions.hex_71.hex_00.Def_D1Bound5_SmallPairLightData23Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared23
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared23.left_parallel_002_part16_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared23.sieve 12
      (PairLightPrepared23.leftCached.drop 404) (PairLightPrepared23.leftRows.drop 404) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared23
end
