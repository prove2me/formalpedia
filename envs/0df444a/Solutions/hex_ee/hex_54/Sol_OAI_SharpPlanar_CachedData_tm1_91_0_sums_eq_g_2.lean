-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_91_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:01:11.54219+00:00
-- url     : https://prove2.me/submissions/53286fdc-9a90-47c8-a7a3-62844da1cbea

import Mathlib
import Definitions.hex_5c.hex_58.Def_OAIQ098G1588
import Definitions.hex_65.hex_c7.Def_OAIQ098G1591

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

namespace tm1_91_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm1_91_0

end SharpPlanar.CachedData

end OAI
end
