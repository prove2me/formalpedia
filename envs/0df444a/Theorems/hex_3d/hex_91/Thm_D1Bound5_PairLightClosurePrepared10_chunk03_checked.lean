-- Prove2me | Theorems.hex_3d.hex_91.Thm_D1Bound5_PairLightClosurePrepared10_chunk03_checked
-- name    : D1Bound5.PairLightClosurePrepared10.chunk03_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:13:15.628742+00:00
-- url     : https://prove2.me/theorems/3d9165a2-df35-4ca2-b63a-1ad792de82dd
-- title:
--   Indexed mutation-closure certificate for prepared pair 10
-- statement:
--   For prepared pair 10, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both signs retain the full original global destination vertex list.
-- source:
--   D1Bound5/SmallPairPureClosure10Chunk03.lean, lines 8-12, SHA-256 8b0e8b5853eca021dec863d142a7a0eefa760964a4a79e5a2a699ee3cd88561b. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_67.hex_67.Def_D1Bound5_SmallPairPureClosureData10Destinations_Definitions
import Definitions.hex_9a.hex_6f.Def_D1Bound5_SmallPairPureClosureData10Vertices_Definitions
import Definitions.hex_5e.hex_78.Def_D1Bound5_SmallPairPureClosureData10_Definitions

section
namespace D1Bound5.PairLightClosurePrepared10
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightClosurePrepared10.chunk03_checked :
    pairLightIndexedWitnessesPrefixBool 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 192) (destinations.drop 192) = true := by sorry

end D1Bound5.PairLightClosurePrepared10
end
