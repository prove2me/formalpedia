-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_12_1.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:21.200567+00:00
-- url     : https://prove2.me/submissions/2ec8dc95-669a-4a34-8cc7-b8ec7efc7d23

import Mathlib
import Definitions.hex_7b.hex_27.Def_OAIQ098G1533
import Definitions.hex_e9.hex_fe.Def_OAIQ098G1550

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

namespace tm1_12_1
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm1_12_1

end SharpPlanar.CachedData

end OAI
end
