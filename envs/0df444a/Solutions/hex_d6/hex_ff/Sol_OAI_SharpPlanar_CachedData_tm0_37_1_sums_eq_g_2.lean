-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_37_1.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:03:34.211319+00:00
-- url     : https://prove2.me/submissions/3c6e6b79-ed9a-4d03-872f-c52e0ef34af3

import Mathlib
import Definitions.hex_8a.hex_72.Def_OAIQ098G1516
import Definitions.hex_30.hex_2f.Def_OAIQ098G1517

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

namespace tm0_37_1
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm0_37_1

end SharpPlanar.CachedData

end OAI
end
