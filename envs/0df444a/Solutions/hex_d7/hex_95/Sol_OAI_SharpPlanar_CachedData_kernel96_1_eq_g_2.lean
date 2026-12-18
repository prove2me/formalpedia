-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.kernel96_1_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:31:53.985385+00:00
-- url     : https://prove2.me/submissions/8f12e13b-ffdb-4bfc-98dd-279de2d697a2

import Mathlib
import Definitions.hex_6b.hex_e9.Def_OAIQ098G1454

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
theorem _root_.solution (j : Fin 6) (i k : Fin 16) : kernel96_1Expr j i k = kernel96_1 j i k := by
  revert j i k; decide
end SharpPlanar.CachedData

end OAI
end
