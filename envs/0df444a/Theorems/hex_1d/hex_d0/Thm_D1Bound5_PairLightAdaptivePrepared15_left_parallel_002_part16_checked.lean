-- Prove2me | Theorems.hex_1d.hex_d0.Thm_D1Bound5_PairLightAdaptivePrepared15_left_parallel_002_part16_checked
-- name    : D1Bound5.PairLightAdaptivePrepared15.left_parallel_002_part16_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:19:51.939149+00:00
-- url     : https://prove2.me/theorems/1dd02113-3684-4b17-a2a1-d0b7a228394f
-- title:
--   Selected-floor prefix certificate for prepared pair 15, left list, part 16
-- statement:
--   For prepared pair 15, left list, part 16, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 2, and the sieve is `PairLightPrepared15.sieve`. Original heads 406 through 417, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelLeft15_002Part16.lean, lines 10-14, SHA-256 577a3c1618f03f18f2e6633f62c449c4acb870ca56ef74a0c4bec1a5289bfb5f. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cb.hex_65.Def_D1Bound5_SmallPairLightData15LeftCached_Definitions
import Definitions.hex_ff.hex_06.Def_D1Bound5_SmallPairLightData15LeftRows_Definitions
import Definitions.hex_bc.hex_30.Def_D1Bound5_SmallPairLightData15Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared15.left_parallel_002_part16_checked :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 12
      (PairLightPrepared15.leftCached.drop 406) (PairLightPrepared15.leftRows.drop 406) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared15
end
