-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel75_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:29:22.532467+00:00
-- url     : https://prove2.me/submissions/c4574858-4526-41d4-ab80-07d09e105c86

import Mathlib
import Definitions.hex_b8.hex_7c.Def_OAIQ098G1445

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel75_1Expr j i k = kernel75_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
