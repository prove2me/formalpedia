-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.hm21_1_0_11.s3_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:29:22.682587+00:00
-- url     : https://prove2.me/submissions/48388331-0fe2-4fed-9fa7-9e1e1e31b795

import Mathlib
import Definitions.hex_bf.hex_ea.Def_OAIQ098G1028
import Definitions.hex_24.hex_5c.Def_OAIQ098G1031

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
namespace hm21_1_0_11
theorem _root_.solution (i : Fin 16) : chunk 3 i = s3 i := by
  revert i; decide
end hm21_1_0_11
end SharpPlanar.CachedData

end OAI
end
