-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel33_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:50.576647+00:00
-- url     : https://prove2.me/submissions/b99bb454-6302-4358-ad9e-13551cb6d1ff

import Mathlib
import Definitions.hex_5e.hex_89.Def_OAIQ098G1417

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel33_1Expr j i k = kernel33_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
