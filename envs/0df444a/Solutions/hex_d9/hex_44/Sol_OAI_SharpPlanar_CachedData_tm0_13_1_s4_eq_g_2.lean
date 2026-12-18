-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_13_1.s4_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:27:40.689975+00:00
-- url     : https://prove2.me/submissions/feeeb50a-30ec-4198-b4bb-54dc0a0bee49

import Mathlib
import Definitions.hex_8d.hex_ef.Def_OAIQ098G1456
import Definitions.hex_ff.hex_35.Def_OAIQ098G1499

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

namespace tm0_13_1
theorem _root_.solution (i : Fin 16) : chunk 4 i = s4 i := by
  revert i; decide
end tm0_13_1

end SharpPlanar.CachedData

end OAI
end
