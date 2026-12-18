-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel40_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:21.006099+00:00
-- url     : https://prove2.me/submissions/7161538a-06b1-4548-9eaf-d1afe58adc8b

import Mathlib
import Definitions.hex_e1.hex_fa.Def_OAIQ098G1421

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel40_1Expr j i k = kernel40_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
