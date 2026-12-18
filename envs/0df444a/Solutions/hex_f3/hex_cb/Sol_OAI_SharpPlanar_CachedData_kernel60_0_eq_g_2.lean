-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel60_0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:03:33.642008+00:00
-- url     : https://prove2.me/submissions/9a161618-3133-4de1-8772-b2a8b057359e

import Mathlib
import Definitions.hex_5d.hex_c3.Def_OAIQ098G1433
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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel60_0Expr j i k = kernel60_0 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
