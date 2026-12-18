-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm15_0_1_12.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:08:17.537089+00:00
-- url     : https://prove2.me/submissions/adcbb11c-cdf5-422a-bb8c-bbc1062ba1ad

import Mathlib
import Definitions.hex_c9.hex_40.Def_OAIQ098G830
import Definitions.hex_14.hex_29.Def_OAIQ098G841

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
namespace hm15_0_1_12
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm15_0_1_12
end SharpPlanar.CachedData

end OAI
end
