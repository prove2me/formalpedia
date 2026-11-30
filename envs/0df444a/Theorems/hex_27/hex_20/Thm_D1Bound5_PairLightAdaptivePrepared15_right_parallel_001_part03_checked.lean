-- Prove2me | Theorems.hex_27.hex_20.Thm_D1Bound5_PairLightAdaptivePrepared15_right_parallel_001_part03_checked
-- name    : D1Bound5.PairLightAdaptivePrepared15.right_parallel_001_part03_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:58:53.962338+00:00
-- url     : https://prove2.me/theorems/2720a4b5-1827-4bb0-abe6-7cf60142d90e
-- title:
--   Selected-floor prefix certificate for prepared pair 15, right list, part 3
-- statement:
--   For prepared pair 15, right list, part 3, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 2, and the sieve is `PairLightPrepared15.sieve`. Original heads 128 through 139, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight15_001Part03.lean, lines 10-14, SHA-256 d605fecb84aa91b4435675748d0db806c7e7cd7e3505c40afff0012ff459cdad. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ff.hex_be.Def_D1Bound5_SmallPairLightData15RightCached_Definitions
import Definitions.hex_62.hex_b6.Def_D1Bound5_SmallPairLightData15RightRows_Definitions
import Definitions.hex_bc.hex_30.Def_D1Bound5_SmallPairLightData15Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared15.right_parallel_001_part03_checked :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 12
      (PairLightPrepared15.rightCached.drop 128) (PairLightPrepared15.rightRows.drop 128) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared15
end
