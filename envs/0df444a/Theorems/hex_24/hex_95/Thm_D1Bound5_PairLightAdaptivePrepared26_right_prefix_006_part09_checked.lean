-- Prove2me | Theorems.hex_24.hex_95.Thm_D1Bound5_PairLightAdaptivePrepared26_right_prefix_006_part09_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.right_prefix_006_part09_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:23:05.44788+00:00
-- url     : https://prove2.me/theorems/2495afb3-097f-461f-97c3-cbf3cee71acf
-- title:
--   Selected-floor prefix certificate for prepared pair 26, right list, part 9
-- statement:
--   For prepared pair 26, right list, part 9, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 551 through 562; every full later-vertex tail retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight26_006Part09.lean, lines 7-11, SHA-256 b0360c2e7f4eb0e8785e5e2ab18de7e6eb82d853e5ab52e12447bedec0c62cb8. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.right_prefix_006_part09_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 12
      (rightCached006.drop 108) (rightRows006.drop 108) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
