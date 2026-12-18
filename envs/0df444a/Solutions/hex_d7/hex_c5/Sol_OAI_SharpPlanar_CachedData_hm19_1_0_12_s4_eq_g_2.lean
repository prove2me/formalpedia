-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm19_1_0_12.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:08:17.561804+00:00
-- url     : https://prove2.me/submissions/875e23ae-487f-4a53-ac46-fdb3f6b8f674

import Mathlib
import Definitions.hex_3c.hex_4e.Def_OAIQ098G910
import Definitions.hex_2b.hex_99.Def_OAIQ098G915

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
namespace hm19_1_0_12
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end hm19_1_0_12
end SharpPlanar.CachedData

end OAI
end
