-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.transStep_r2_10_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:35:41.125906+00:00
-- url     : https://prove2.me/submissions/ef803d3d-956a-4960-892c-b4c84a490b63

import Mathlib
import Definitions.hex_c6.hex_d4.Def_OAIQ098E031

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
theorem _root_.solution : ∀ k : Fin 16, transStepExpr 2 10 k = transStep_r2_10 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
