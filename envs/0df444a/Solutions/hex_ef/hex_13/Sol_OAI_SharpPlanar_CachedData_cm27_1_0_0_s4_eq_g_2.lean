-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.cm27_1_0_0.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:34:20.337966+00:00
-- url     : https://prove2.me/submissions/90ef1cb6-1f16-434d-aa9a-7b62a62bc6b9

import Mathlib
import Definitions.hex_73.hex_d9.Def_OAIQ098G133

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
namespace cm27_1_0_0
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end cm27_1_0_0
end SharpPlanar.CachedData

end OAI
end
