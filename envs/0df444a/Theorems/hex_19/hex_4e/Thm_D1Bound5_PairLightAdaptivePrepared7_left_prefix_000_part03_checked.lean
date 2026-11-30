-- Prove2me | Theorems.hex_19.hex_4e.Thm_D1Bound5_PairLightAdaptivePrepared7_left_prefix_000_part03_checked
-- name    : D1Bound5.PairLightAdaptivePrepared7.left_prefix_000_part03_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:18:45.075086+00:00
-- url     : https://prove2.me/theorems/194eaf3f-e98b-413d-85cc-6a2194e8292a
-- title:
--   Selected-floor prefix certificate for prepared pair 7, left list, part 3
-- statement:
--   For prepared pair 7, left list, part 3, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared7.sieve`. Original heads 36 through 47, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft7_000Part03.lean, lines 11-16, SHA-256 951f855252da18507d53faffd086fd1634c33395c64ffacab91e271f434f70b6. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_03.hex_6a.Def_D1Bound5_SmallPairLightData7LeftCached_Definitions
import Definitions.hex_de.hex_a9.Def_D1Bound5_SmallPairLightData7LeftRows_Definitions
import Definitions.hex_8c.hex_da.Def_D1Bound5_SmallPairLightData7Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared7
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared7.left_prefix_000_part03_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared7.sieve 12
      (PairLightPrepared7.leftCached.drop 36)
      (PairLightPrepared7.leftRows.drop 36) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared7
end
