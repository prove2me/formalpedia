-- Prove2me | Theorems.hex_0e.hex_b1.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_002_part05_checked
-- name    : D1Bound5.PairLightAdaptivePrepared30.right_parallel_002_part05_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:18:49.851981+00:00
-- url     : https://prove2.me/theorems/0eb1ab8a-8cfe-4ddf-b8bc-8b863fd43656
-- title:
--   Selected-floor prefix certificate for prepared pair 30, right list, part 5
-- statement:
--   For prepared pair 30, right list, part 5, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared30.sieve`. Original heads 274 through 285, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight30_002Part05.lean, lines 10-14, SHA-256 e706b82ba7003367036014546d9d34e5f89bb7d8bf9e93dfb26080027006ab1a. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightAdaptivePrepared30.right_parallel_002_part05_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 12
      (PairLightPrepared30.rightCached.drop 274) (PairLightPrepared30.rightRows.drop 274) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared30
end
