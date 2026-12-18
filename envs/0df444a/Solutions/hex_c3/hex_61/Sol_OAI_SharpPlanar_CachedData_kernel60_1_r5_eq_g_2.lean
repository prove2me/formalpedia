-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel60_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:53.041427+00:00
-- url     : https://prove2.me/submissions/304a2b1b-18d6-497c-99d7-a72dbc772523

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
theorem _root_.solution (i k : Fin 16) : kernel60_1Expr 5 i k = kernel60_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
