-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel100_0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:07:46.311113+00:00
-- url     : https://prove2.me/submissions/defa7b8b-ec19-4d02-9c2f-c4a25de55117

import Mathlib
import Definitions.hex_3c.hex_20.Def_OAIQ098G1406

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel100_0Expr j i k = kernel100_0 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
