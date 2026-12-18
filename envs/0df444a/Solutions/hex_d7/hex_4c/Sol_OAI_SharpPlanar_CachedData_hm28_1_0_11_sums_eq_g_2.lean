-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm28_1_0_11.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:09:20.359146+00:00
-- url     : https://prove2.me/submissions/8dfab29e-1350-4759-bab9-f348e1553826

import Mathlib
import Definitions.hex_03.hex_48.Def_OAIQ098G1091
import Definitions.hex_5a.hex_9b.Def_OAIQ098G1108

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical
namespace hm28_1_0_11
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end hm28_1_0_11
end SharpPlanar.CachedData

end OAI
end
