-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_57_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:53.032805+00:00
-- url     : https://prove2.me/submissions/a83600d0-4fd4-4491-82ae-c22202ec79a7

import Mathlib
import Definitions.hex_fa.hex_e5.Def_OAIQ098G1570
import Definitions.hex_66.hex_49.Def_OAIQ098G1576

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

namespace tm1_57_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm1_57_0

end SharpPlanar.CachedData

end OAI
end
