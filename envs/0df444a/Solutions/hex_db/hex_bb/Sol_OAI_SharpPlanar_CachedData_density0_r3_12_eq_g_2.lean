-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density0_r3_12_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:31:54.550114+00:00
-- url     : https://prove2.me/submissions/f10cf49d-43f2-4809-92c3-4a6bd897ac67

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
theorem _root_.solution : ∀ k : Fin 16, density0Expr 3 12 k = density0_r3_12 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
