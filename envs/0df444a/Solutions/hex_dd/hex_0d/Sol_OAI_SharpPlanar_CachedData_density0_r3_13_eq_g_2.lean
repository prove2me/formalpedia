-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density0_r3_13_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:12:39.77321+00:00
-- url     : https://prove2.me/submissions/38fc78ee-4efb-4ffa-8ef5-9d54684b5405

import Mathlib
import Definitions.hex_ea.hex_e4.Def_OAIQ098G389
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397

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
theorem _root_.solution : ∀ k : Fin 16, density0Expr 3 13 k = density0_r3_13 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
