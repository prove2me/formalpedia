-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel61_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:00:53.634829+00:00
-- url     : https://prove2.me/submissions/b97254bf-0f09-4f49-b59b-dfb0920b12bb

import Mathlib
import Definitions.hex_4b.hex_4e.Def_OAIQ098G1434

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
theorem _root_.solution (i k : Fin 16) : kernel61_0Expr 5 i k = kernel61_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
