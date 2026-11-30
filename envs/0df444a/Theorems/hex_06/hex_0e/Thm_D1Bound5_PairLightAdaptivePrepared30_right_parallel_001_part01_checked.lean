-- Prove2me | Theorems.hex_06.hex_0e.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_001_part01_checked
-- name    : D1Bound5.PairLightAdaptivePrepared30.right_parallel_001_part01_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:18:45.903034+00:00
-- url     : https://prove2.me/theorems/060e64b1-5b33-49a0-828d-22bd838eded1
-- title:
--   Selected-floor prefix certificate for prepared pair 30, right list, part 1
-- statement:
--   For prepared pair 30, right list, part 1, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared30.sieve`. Original heads 104 through 115, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight30_001Part01.lean, lines 10-14, SHA-256 a827f1fb372ce46726b43c31ec1cafae772c9b729c2f25c3a7d3a8b6107bd3d6. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_a2.hex_80.Def_D1Bound5_SmallPairLightData30RightCached_Definitions
import Definitions.hex_55.hex_47.Def_D1Bound5_SmallPairLightData30RightRows_Definitions
import Definitions.hex_8a.hex_b6.Def_D1Bound5_SmallPairLightData30Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared30
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared30.right_parallel_001_part01_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 12
      (PairLightPrepared30.rightCached.drop 104) (PairLightPrepared30.rightRows.drop 104) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared30
end
