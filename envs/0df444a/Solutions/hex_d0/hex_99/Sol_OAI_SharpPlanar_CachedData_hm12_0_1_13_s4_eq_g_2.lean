-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm12_0_1_13.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:55:16.177726+00:00
-- url     : https://prove2.me/submissions/097f883c-cdf1-4c3b-9fb5-c12e7cffd761

import Mathlib
import Definitions.hex_c0.hex_c8.Def_OAIQ098G783
import Definitions.hex_bc.hex_75.Def_OAIQ098G796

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
namespace hm12_0_1_13
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end hm12_0_1_13
end SharpPlanar.CachedData

end OAI
end
