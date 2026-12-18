-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r5_12_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:21.225008+00:00
-- url     : https://prove2.me/submissions/8caf8c88-34da-4a1a-abee-7801c39c241b

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Definitions.hex_b4.hex_35.Def_OAIQ098G406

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
theorem _root_.solution : ∀ k : Fin 16, density1Expr 5 12 k = density1_r5_12 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
