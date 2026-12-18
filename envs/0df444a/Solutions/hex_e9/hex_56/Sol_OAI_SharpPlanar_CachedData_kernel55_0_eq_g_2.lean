-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel55_0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:01:39.582606+00:00
-- url     : https://prove2.me/submissions/915168ed-51ef-479a-8ead-9c3c20734602

import Mathlib
import Definitions.hex_75.hex_0e.Def_OAIQ098G1431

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel55_0Expr j i k = kernel55_0 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
