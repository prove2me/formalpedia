-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm13_0_0_12.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:56:26.409763+00:00
-- url     : https://prove2.me/submissions/9e955f43-0403-4fff-8abe-0a09040a8070

import Mathlib
import Definitions.hex_53.hex_96.Def_OAIQ098G788
import Definitions.hex_13.hex_33.Def_OAIQ098G813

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
namespace hm13_0_0_12
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm13_0_0_12
end SharpPlanar.CachedData

end OAI
end
