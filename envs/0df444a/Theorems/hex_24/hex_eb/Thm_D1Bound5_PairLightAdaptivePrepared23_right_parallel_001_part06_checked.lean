-- Prove2me | Theorems.hex_24.hex_eb.Thm_D1Bound5_PairLightAdaptivePrepared23_right_parallel_001_part06_checked
-- name    : D1Bound5.PairLightAdaptivePrepared23.right_parallel_001_part06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:07:12.994773+00:00
-- url     : https://prove2.me/theorems/24ebf861-76cd-40fa-9cdc-811659b5e0ba
-- title:
--   Selected-floor prefix certificate for prepared pair 23, right list, part 6
-- statement:
--   For prepared pair 23, right list, part 6, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared23.sieve`. Original heads 164 through 175, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight23_001Part06.lean, lines 10-14, SHA-256 7a003e46fe3c14d1ee8f75d71f8e90c0a39108f6e8462ddd829c5536f842f07c. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_25.hex_b1.Def_D1Bound5_SmallPairLightData23RightCached_Definitions
import Definitions.hex_bf.hex_e8.Def_D1Bound5_SmallPairLightData23RightRows_Definitions
import Definitions.hex_71.hex_00.Def_D1Bound5_SmallPairLightData23Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared23
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared23.right_parallel_001_part06_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared23.sieve 12
      (PairLightPrepared23.rightCached.drop 164) (PairLightPrepared23.rightRows.drop 164) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared23
end
