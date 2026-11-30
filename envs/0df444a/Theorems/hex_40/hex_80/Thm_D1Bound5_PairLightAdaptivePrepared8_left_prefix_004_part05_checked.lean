-- Prove2me | Theorems.hex_40.hex_80.Thm_D1Bound5_PairLightAdaptivePrepared8_left_prefix_004_part05_checked
-- name    : D1Bound5.PairLightAdaptivePrepared8.left_prefix_004_part05_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:06:26.483045+00:00
-- url     : https://prove2.me/theorems/408029d3-18a0-4a63-a44c-75f8ee689af3
-- title:
--   Selected-floor prefix certificate for prepared pair 8, left list, part 5
-- statement:
--   For prepared pair 8, left list, part 5, the selected-floor certificate succeeds for at most `19` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared8.sieve`. Original heads 357 through 375, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft8_004Part05.lean, lines 11-16, SHA-256 002ac81aa80cf6a73f4baff58234a9c3261f82bfa2fc8b892c62206c981e517a. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_48.hex_76.Def_D1Bound5_SmallPairLightData8LeftCached_Definitions
import Definitions.hex_87.hex_f6.Def_D1Bound5_SmallPairLightData8LeftRows_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared8.left_prefix_004_part05_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared8.sieve 19
      (PairLightPrepared8.leftCached.drop 357)
      (PairLightPrepared8.leftRows.drop 357) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared8
end
