-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel61_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:08:52.91753+00:00
-- url     : https://prove2.me/submissions/2a229604-cec2-4433-b1a3-4c6813faabed

import Mathlib
import Definitions.hex_4b.hex_4e.Def_OAIQ098G1434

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
theorem _root_.solution (i k : Fin 16) : kernel61_1Expr 5 i k = kernel61_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
