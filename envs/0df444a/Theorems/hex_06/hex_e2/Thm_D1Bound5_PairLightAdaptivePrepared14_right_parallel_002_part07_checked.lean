-- Prove2me | Theorems.hex_06.hex_e2.Thm_D1Bound5_PairLightAdaptivePrepared14_right_parallel_002_part07_checked
-- name    : D1Bound5.PairLightAdaptivePrepared14.right_parallel_002_part07_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:32:33.623981+00:00
-- url     : https://prove2.me/theorems/06e2447f-9a11-4ee0-95f1-d05170177336
-- title:
--   Selected-floor prefix certificate for prepared pair 14, right list, part 7
-- statement:
--   For prepared pair 14, right list, part 7, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 2, and the sieve is `PairLightPrepared14.sieve`. Original heads 286 through 297, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight14_002Part07.lean, lines 10-14, SHA-256 9ef343f16ea74c4e37b035c455a605e075bce653e668d9077b71df98333de16d. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_12.hex_f0.Def_D1Bound5_SmallPairLightData14RightCached_Definitions
import Definitions.hex_da.hex_3c.Def_D1Bound5_SmallPairLightData14RightRows_Definitions
import Definitions.hex_01.hex_a6.Def_D1Bound5_SmallPairLightData14Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared14
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared14.right_parallel_002_part07_checked :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared14.sieve 12
      (PairLightPrepared14.rightCached.drop 286) (PairLightPrepared14.rightRows.drop 286) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared14
end
