-- Prove2me | Theorems.hex_00.hex_a3.Thm_D1Bound5_PairLightClosurePrepared10_chunk06_checked
-- name    : D1Bound5.PairLightClosurePrepared10.chunk06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:59:33.800869+00:00
-- url     : https://prove2.me/theorems/00a3b801-a6cd-4024-962a-4213a15d8e00
-- title:
--   Indexed mutation-closure certificate for prepared pair 10
-- statement:
--   For prepared pair 10, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both signs retain the full original global destination vertex list.
-- source:
--   D1Bound5/SmallPairPureClosure10Chunk06.lean, lines 8-12, SHA-256 8e08045a6526fd9a1928f6b3e22fa19eb46925f4a593889d491a82768c1edb64. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightClosurePrepared10.chunk06_checked :
    pairLightIndexedWitnessesPrefixBool 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 384) (destinations.drop 384) = true := by sorry

end D1Bound5.PairLightClosurePrepared10
end
