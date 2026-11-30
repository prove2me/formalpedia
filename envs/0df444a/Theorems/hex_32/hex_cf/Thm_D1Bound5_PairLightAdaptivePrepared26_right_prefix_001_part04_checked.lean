-- Prove2me | Theorems.hex_32.hex_cf.Thm_D1Bound5_PairLightAdaptivePrepared26_right_prefix_001_part04_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.right_prefix_001_part04_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:23:10.071233+00:00
-- url     : https://prove2.me/theorems/32cf2404-92dd-4766-95fd-41a32e3ab99e
-- title:
--   Selected-floor prefix certificate for prepared pair 26, right list, part 4
-- statement:
--   For prepared pair 26, right list, part 4, the selected-floor certificate succeeds for at most `3` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 66 through 68; all later vertices retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight26_001Part04.lean, lines 7-11, SHA-256 22df3af27f9aab5618535863ac807795700e03d1ecaf6479c6bb4d83914e1e3b. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.right_prefix_001_part04_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 3
      (rightCached001.drop 12) (rightRows001.drop 12) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
