-- Prove2me | Theorems.hex_2b.hex_83.Thm_D1Bound5_PairLightAdaptivePrepared18_right_prefix_000_part02_checked
-- name    : D1Bound5.PairLightAdaptivePrepared18.right_prefix_000_part02_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:09:31.620309+00:00
-- url     : https://prove2.me/theorems/2b8358c5-5afa-4955-a8fd-a0d372ee0424
-- title:
--   Selected-floor prefix certificate for prepared pair 18, right list, part 2
-- statement:
--   For prepared pair 18, right list, part 2, the selected-floor certificate succeeds for at most `54` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared18.sieve`. Original heads 77 through 130; each retains its entire original tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight18_000Part02.lean, lines 7-11, SHA-256 38ab222243e95de078e32909c0f887a25dfbab8a0b069928e7aeff89f92a7199. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_13.hex_91.Def_D1Bound5_SmallPairLightAdaptiveData18_Definitions
import Definitions.hex_f0.hex_44.Def_D1Bound5_SmallPairLightData18_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared18
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared18.right_prefix_000_part02_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared18.sieve 54
      (rightCached000.drop 77) (rightRows000.drop 77) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared18
end
