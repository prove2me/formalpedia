-- Prove2me | Theorems.hex_05.hex_96.Thm_D1Bound5_PairLightAdaptivePrepared6_left_prefix_002_checked
-- name    : D1Bound5.PairLightAdaptivePrepared6.left_prefix_002_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:24:40.770171+00:00
-- url     : https://prove2.me/theorems/059650c1-e242-42ee-b517-41ff878d90cd
-- title:
--   Selected-floor prefix certificate for prepared pair 6, left list
-- statement:
--   For prepared pair 6, left list, the selected-floor certificate succeeds for at most `82` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared6.sieve`.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft6_002.lean, lines 15-50, SHA-256 a2a798386d20504ddee6d7128b98578f3b25aa3622dee01858e7384037a34221. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_5c.hex_73.Def_D1Bound5_SmallPairLightAdaptiveData6_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightAdaptivePrepared6.left_prefix_002_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared6.sieve 82
      leftCached002 leftRows002 = true := by sorry

end D1Bound5.PairLightAdaptivePrepared6
end
