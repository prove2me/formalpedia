-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r3_14_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:04.845484+00:00
-- url     : https://prove2.me/submissions/714acb9d-1f6e-4a77-9566-89cdbf288490

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Definitions.hex_88.hex_e3.Def_OAIQ098G402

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
theorem _root_.solution : ∀ k : Fin 16, density1Expr 3 14 k = density1_r3_14 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
