-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_63_1.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:29:22.736682+00:00
-- url     : https://prove2.me/submissions/fb1ce137-fbcf-4a67-b3c5-3a1dbb98964e

import Mathlib
import Definitions.hex_1a.hex_e0.Def_OAIQ098G1513
import Definitions.hex_17.hex_9a.Def_OAIQ098G1530

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid

namespace tm0_63_1
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm0_63_1

end SharpPlanar.CachedData

end OAI
end
