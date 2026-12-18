-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm1_91_0.s0_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:00:14.778599+00:00
-- url     : https://prove2.me/submissions/deab5601-1757-4b09-9895-fec49eff28f0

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
theorem _root_.solution (i : Fin 16) : chunk 0 i = s0 i := by
  revert i; decide
end tm1_91_0

end SharpPlanar.CachedData

end OAI
end
