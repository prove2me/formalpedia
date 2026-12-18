-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm24_1_0_10.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:15:18.390508+00:00
-- url     : https://prove2.me/submissions/b0caea96-31d5-44cb-b34d-ed5d14556182

import Mathlib
import Definitions.hex_12.hex_ca.Def_OAIQ098G1030
import Definitions.hex_d7.hex_1d.Def_OAIQ098G1049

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
namespace hm24_1_0_10
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end hm24_1_0_10
end SharpPlanar.CachedData

end OAI
end
