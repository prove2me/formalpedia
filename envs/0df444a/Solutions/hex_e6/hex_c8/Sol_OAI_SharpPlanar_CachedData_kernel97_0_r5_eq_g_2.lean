-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel97_0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:09:18.222681+00:00
-- url     : https://prove2.me/submissions/559e313a-2e9e-4f0c-b530-5e64d7613abc

import Mathlib
import Definitions.hex_b3.hex_5c.Def_OAIQ098G1455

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
theorem _root_.solution (i k : Fin 16) : kernel97_0Expr 5 i k = kernel97_0_r5 i k := by
  revert i k; decide
end SharpPlanar.CachedData

end OAI
end
