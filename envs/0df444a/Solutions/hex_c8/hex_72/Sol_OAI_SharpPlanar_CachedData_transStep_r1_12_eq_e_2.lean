-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.transStep_r1_12_eq_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:31:54.627896+00:00
-- url     : https://prove2.me/submissions/5107fd10-a617-4429-a6b1-94565cbca320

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
theorem _root_.solution : ∀ k : Fin 16, transStepExpr 1 12 k = transStep_r1_12 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
