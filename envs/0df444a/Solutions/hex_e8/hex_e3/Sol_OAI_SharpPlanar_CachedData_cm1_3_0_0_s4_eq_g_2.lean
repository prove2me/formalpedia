-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.cm1_3_0_0.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:55:16.457405+00:00
-- url     : https://prove2.me/submissions/696e14a3-462c-4e05-b450-f30f53d201b0

import Mathlib
import Definitions.hex_38.hex_18.Def_OAIQ098G030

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
namespace cm1_3_0_0
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end cm1_3_0_0
end SharpPlanar.CachedData

end OAI
end
