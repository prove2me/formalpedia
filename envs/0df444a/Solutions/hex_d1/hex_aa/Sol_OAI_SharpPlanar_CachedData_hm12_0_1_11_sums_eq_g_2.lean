-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm12_0_1_11.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:08.147194+00:00
-- url     : https://prove2.me/submissions/8b7ffc7a-1ca4-4ec4-8226-9829aeae2f83

import Mathlib
import Definitions.hex_c0.hex_c8.Def_OAIQ098G783
import Definitions.hex_1a.hex_01.Def_OAIQ098G794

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
namespace hm12_0_1_11
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm12_0_1_11
end SharpPlanar.CachedData

end OAI
end
