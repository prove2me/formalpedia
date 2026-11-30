-- Prove2me | Theorems.hex_17.hex_e5.Thm_D1Bound5_PairLightAdaptivePrepared6_right_prefix_005_part03_checked
-- name    : D1Bound5.PairLightAdaptivePrepared6.right_prefix_005_part03_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:28:08.08842+00:00
-- url     : https://prove2.me/theorems/17e55a25-6e4f-4700-b58f-49200e3ab43f
-- title:
--   Selected-floor prefix certificate for prepared pair 6, right list, part 3
-- statement:
--   For prepared pair 6, right list, part 3, the selected-floor certificate succeeds for at most `19` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared6.sieve`. Original heads 638 through 656, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight6_005Part03.lean, lines 11-16, SHA-256 04f33df14d52f389b45a4d4f72fd7262f0df667ba1b29b59d7a404c3dabbd3d0. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_46.hex_ae.Def_D1Bound5_SmallPairLightData6RightCached_Definitions
import Definitions.hex_0b.hex_ce.Def_D1Bound5_SmallPairLightData6RightRows_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared6.right_prefix_005_part03_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared6.sieve 19
      (PairLightPrepared6.rightCached.drop 638)
      (PairLightPrepared6.rightRows.drop 638) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared6
end
