-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.tm0_91_0.sums_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:56:46.744198+00:00
-- url     : https://prove2.me/submissions/915a5809-1e3c-4bac-a352-0f10b26589b5

import Mathlib
import Definitions.hex_7b.hex_27.Def_OAIQ098G1533
import Definitions.hex_f9.hex_71.Def_OAIQ098G1542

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
namespace tm0_91_0
theorem _root_.solution (j : Fin 6) (i : Fin 16) : chunk j i = sums j i := by
  revert j i; decide
end tm0_91_0

end SharpPlanar.CachedData

end OAI
end
