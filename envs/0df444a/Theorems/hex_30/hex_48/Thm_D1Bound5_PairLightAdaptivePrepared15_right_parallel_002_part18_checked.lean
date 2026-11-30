-- Prove2me | Theorems.hex_30.hex_48.Thm_D1Bound5_PairLightAdaptivePrepared15_right_parallel_002_part18_checked
-- name    : D1Bound5.PairLightAdaptivePrepared15.right_parallel_002_part18_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:01:01.766716+00:00
-- url     : https://prove2.me/theorems/3048f7e3-fc50-4aeb-b4dc-20dbfcd7ac0c
-- title:
--   Selected-floor prefix certificate for prepared pair 15, right list, part 18
-- statement:
--   For prepared pair 15, right list, part 18, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 2, and the sieve is `PairLightPrepared15.sieve`. Original heads 430 through 441, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight15_002Part18.lean, lines 10-14, SHA-256 e7c583ead1f59f077bd11727e3be4a1c87bd5df0dedc660e9e2710d884afeff9. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightAdaptivePrepared15.right_parallel_002_part18_checked :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 12
      (PairLightPrepared15.rightCached.drop 430) (PairLightPrepared15.rightRows.drop 430) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared15
end
