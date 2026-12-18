-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel51_0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:01:11.356919+00:00
-- url     : https://prove2.me/submissions/1f4bfd12-61bf-4078-b47f-f312904b42f0

import Mathlib
import Definitions.hex_37.hex_d2.Def_OAIQ098G1427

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel51_0Expr j i k = kernel51_0 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
