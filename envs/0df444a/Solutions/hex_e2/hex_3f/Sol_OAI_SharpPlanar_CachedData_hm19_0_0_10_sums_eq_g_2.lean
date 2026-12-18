-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm19_0_0_10.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:52.869074+00:00
-- url     : https://prove2.me/submissions/c0c68138-5bb2-4c59-9160-0b383821c984

import Mathlib
import Definitions.hex_59.hex_87.Def_OAIQ098G886
import Definitions.hex_21.hex_6a.Def_OAIQ098G892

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
namespace hm19_0_0_10
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm19_0_0_10
end SharpPlanar.CachedData

end OAI
end
