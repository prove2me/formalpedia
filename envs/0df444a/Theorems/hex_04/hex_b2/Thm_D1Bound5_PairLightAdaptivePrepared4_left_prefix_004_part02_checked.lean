-- Prove2me | Theorems.hex_04.hex_b2.Thm_D1Bound5_PairLightAdaptivePrepared4_left_prefix_004_part02_checked
-- name    : D1Bound5.PairLightAdaptivePrepared4.left_prefix_004_part02_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:07:28.129778+00:00
-- url     : https://prove2.me/theorems/04b2e9b4-08b7-4278-b455-1f0a8fc60a03
-- title:
--   Selected-floor prefix certificate for prepared pair 4, left list, part 2
-- statement:
--   For prepared pair 4, left list, part 2, the selected-floor certificate succeeds for at most `64` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared4.sieve`. Original heads 486 through 549, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft4_004Part02.lean, lines 11-16, SHA-256 768ae5e4d3fff4f0998046ebe41e17481708f2f4b3bed7953630d85fcd0addb4. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cf.hex_d8.Def_D1Bound5_SmallPairLightData4LeftCached_Definitions
import Definitions.hex_99.hex_ed.Def_D1Bound5_SmallPairLightData4LeftRows_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared4.left_prefix_004_part02_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 64
      (PairLightPrepared4.leftCached.drop 486)
      (PairLightPrepared4.leftRows.drop 486) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared4
end
