-- Prove2me | Theorems.hex_2c.hex_a0.Thm_D1Bound5_PairLightAdaptivePrepared26_right_prefix_002_part19_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.right_prefix_002_part19_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:13:16.266357+00:00
-- url     : https://prove2.me/theorems/2ca0ab0f-6112-4d3c-af47-3253e21c479b
-- title:
--   Selected-floor prefix certificate for prepared pair 26, right list, part 19
-- statement:
--   For prepared pair 26, right list, part 19, the selected-floor certificate succeeds for at most `3` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 170 through 172; all later vertices retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight26_002Part19.lean, lines 7-11, SHA-256 7d3327c0e3f90cd97eed799a0c1dcc01f3453cfa96deb97005bcba2c71cf9e13. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.right_prefix_002_part19_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 3
      (rightCached002.drop 57) (rightRows002.drop 57) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
