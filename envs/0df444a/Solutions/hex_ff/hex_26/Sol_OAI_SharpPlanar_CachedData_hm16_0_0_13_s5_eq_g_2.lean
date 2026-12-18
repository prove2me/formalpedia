-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm16_0_0_13.s5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:07:46.804079+00:00
-- url     : https://prove2.me/submissions/e47c1578-52e6-442a-b027-dcb793fdab5e

import Mathlib
import Definitions.hex_bd.hex_28.Def_OAIQ098G862
import Definitions.hex_4b.hex_99.Def_OAIQ098G872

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
namespace hm16_0_0_13
theorem _root_.solution (i : Fin 16) : chunk 5 i = s5 i := by
  revert i; decide
end hm16_0_0_13
end SharpPlanar.CachedData

end OAI
end
