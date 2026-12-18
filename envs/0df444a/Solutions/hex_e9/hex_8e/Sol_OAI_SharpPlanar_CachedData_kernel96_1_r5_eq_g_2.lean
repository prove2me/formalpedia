-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel96_1_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:28:42.443061+00:00
-- url     : https://prove2.me/submissions/b74b878b-a990-4b0f-afc3-23fbd5da0fa3

import Mathlib
import Definitions.hex_6b.hex_e9.Def_OAIQ098G1454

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
theorem _root_.solution (i k : Fin 16) : kernel96_1Expr 5 i k = kernel96_1_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
