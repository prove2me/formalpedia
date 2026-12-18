-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_36_0.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:31:54.037302+00:00
-- url     : https://prove2.me/submissions/1245697d-26d0-4d05-8fba-994600def80c

import Mathlib
import Definitions.hex_b5.hex_11.Def_OAIQ098G1510
import Definitions.hex_1a.hex_e0.Def_OAIQ098G1513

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
namespace tm0_36_0
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end tm0_36_0

end SharpPlanar.CachedData

end OAI
end
