-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel45_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:56:46.808794+00:00
-- url     : https://prove2.me/submissions/ded22579-6841-469b-bb78-df71b38685b3

import Mathlib
import Definitions.hex_50.hex_95.Def_OAIQ098G1424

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel45_1Expr j i k = kernel45_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
