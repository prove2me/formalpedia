-- Prove2me | Theorems.hex_1c.hex_28.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_000_part01_checked
-- name    : D1Bound5.PairLightAdaptivePrepared4.right_prefix_000_part01_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:25:00.518407+00:00
-- url     : https://prove2.me/theorems/1c2879f4-376b-4d82-87d1-7268ef34fc3f
-- title:
--   Selected-floor prefix certificate for prepared pair 4, right list, part 1
-- statement:
--   For prepared pair 4, right list, part 1, the selected-floor certificate succeeds for at most `11` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared4.sieve`. Original heads 11 through 21, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight4_000Part01.lean, lines 11-16, SHA-256 43bfd4f101434797ac6858ebe616bf356d16b44d554a83d201b80161c5fce0ab. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c9.hex_cf.Def_D1Bound5_SmallPairLightData4RightCached_Definitions
import Definitions.hex_13.hex_2e.Def_D1Bound5_SmallPairLightData4RightRows_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared4.right_prefix_000_part01_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 11
      (PairLightPrepared4.rightCached.drop 11)
      (PairLightPrepared4.rightRows.drop 11) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared4
end
