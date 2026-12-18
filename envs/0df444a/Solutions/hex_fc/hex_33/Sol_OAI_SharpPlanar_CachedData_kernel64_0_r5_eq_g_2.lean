-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel64_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:33:51.078057+00:00
-- url     : https://prove2.me/submissions/92d4403e-9f09-4cb8-a735-a2231317a78e

import Mathlib
import Definitions.hex_fc.hex_1a.Def_OAIQ098G1438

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
theorem _root_.solution (i k : Fin 16) : kernel64_0Expr 5 i k = kernel64_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
