-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r1_13_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:43.409719+00:00
-- url     : https://prove2.me/submissions/b570bfba-4117-44f8-8dde-10f1e129f4b4

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Definitions.hex_5e.hex_ca.Def_OAIQ098G398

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
theorem _root_.solution : ∀ k : Fin 16, density1Expr 1 13 k = density1_r1_13 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
