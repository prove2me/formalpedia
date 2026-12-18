-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_63_1.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:35:24.258755+00:00
-- url     : https://prove2.me/submissions/25ca8111-70f2-4fa1-98bc-6df978fd3335

import Mathlib
import Definitions.hex_fa.hex_e5.Def_OAIQ098G1570
import Definitions.hex_ce.hex_a8.Def_OAIQ098G1579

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

namespace tm1_63_1
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm1_63_1

end SharpPlanar.CachedData

end OAI
end
