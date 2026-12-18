-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm19_1_1_13.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:01:11.873003+00:00
-- url     : https://prove2.me/submissions/bd6491a8-2940-4dab-98e0-0a676f5a0dec

import Mathlib
import Definitions.hex_43.hex_9f.Def_OAIQ098G924
import Definitions.hex_ae.hex_2e.Def_OAIQ098G925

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
namespace hm19_1_1_13
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm19_1_1_13
end SharpPlanar.CachedData

end OAI
end
