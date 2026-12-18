-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.cm12_1_0_0.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:33:51.156421+00:00
-- url     : https://prove2.me/submissions/756e14f1-615a-4e90-a5b2-f9071e10afb8

import Mathlib
import Definitions.hex_a3.hex_24.Def_OAIQ098G109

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
namespace cm12_1_0_0
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end cm12_1_0_0
end SharpPlanar.CachedData

end OAI
end
