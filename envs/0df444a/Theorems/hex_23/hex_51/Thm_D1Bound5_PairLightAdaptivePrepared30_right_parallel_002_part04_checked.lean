-- Prove2me | Theorems.hex_23.hex_51.Thm_D1Bound5_PairLightAdaptivePrepared30_right_parallel_002_part04_checked
-- name    : D1Bound5.PairLightAdaptivePrepared30.right_parallel_002_part04_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:28:57.279654+00:00
-- url     : https://prove2.me/theorems/235197cc-f028-447b-8804-d1ed6559ea57
-- title:
--   Selected-floor prefix certificate for prepared pair 30, right list, part 4
-- statement:
--   For prepared pair 30, right list, part 4, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared30.sieve`. Original heads 262 through 273, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight30_002Part04.lean, lines 10-14, SHA-256 1eb601991003bcd06d762fbef310371fbf278f660094217e6e88f2df5658194b. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightAdaptivePrepared30.right_parallel_002_part04_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 12
      (PairLightPrepared30.rightCached.drop 262) (PairLightPrepared30.rightRows.drop 262) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared30
end
