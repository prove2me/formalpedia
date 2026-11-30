-- Prove2me | Theorems.hex_33.hex_f9.Thm_D1Bound5_PairLightAdaptivePrepared23_right_parallel_002_part01_checked
-- name    : D1Bound5.PairLightAdaptivePrepared23.right_parallel_002_part01_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:13:06.167281+00:00
-- url     : https://prove2.me/theorems/33f9f8bb-fcab-4a99-9fdd-ad4d3eceea3d
-- title:
--   Selected-floor prefix certificate for prepared pair 23, right list, part 1
-- statement:
--   For prepared pair 23, right list, part 1, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared23.sieve`. Original heads 226 through 237, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight23_002Part01.lean, lines 10-14, SHA-256 2e3b21dc9254e85b466a843f58b38e95b2a3a9a9f81a82a6c07128fe9f3dee91. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightAdaptivePrepared23.right_parallel_002_part01_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared23.sieve 12
      (PairLightPrepared23.rightCached.drop 226) (PairLightPrepared23.rightRows.drop 226) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared23
end
