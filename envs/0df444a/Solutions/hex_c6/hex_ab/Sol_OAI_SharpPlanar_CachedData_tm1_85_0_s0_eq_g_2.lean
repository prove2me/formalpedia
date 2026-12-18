-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_85_0.s0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:58:54.420478+00:00
-- url     : https://prove2.me/submissions/0a3157d9-67b3-4200-aad0-160d6d1980f8

import Mathlib
import Definitions.hex_fa.hex_e5.Def_OAIQ098G1570
import Definitions.hex_eb.hex_ff.Def_OAIQ098G1587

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

namespace tm1_85_0
theorem _root_.solution (i : Fin 16) : chunk 0 i = s0 i := by
  revert i; decide
end tm1_85_0

end SharpPlanar.CachedData

end OAI
end
