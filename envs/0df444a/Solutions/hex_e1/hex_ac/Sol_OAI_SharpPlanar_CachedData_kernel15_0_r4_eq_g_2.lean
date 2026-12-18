-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel15_0_r4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:13:59.13239+00:00
-- url     : https://prove2.me/submissions/e10ca8e9-c83f-48e7-ab58-97f547c7bd5c

import Mathlib
import Definitions.hex_d2.hex_24.Def_OAIQ098G121
import Definitions.hex_32.hex_31.Def_OAIQ098G302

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
theorem _root_.solution (i k : Fin 16) : kernel15_0Expr 4 i k = kernel15_0_r4 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
