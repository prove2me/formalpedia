-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel55_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:08:25.827172+00:00
-- url     : https://prove2.me/submissions/52d6f5c1-6505-4f04-a6fe-58cc5defad6d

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel55_1Expr j i k = kernel55_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
