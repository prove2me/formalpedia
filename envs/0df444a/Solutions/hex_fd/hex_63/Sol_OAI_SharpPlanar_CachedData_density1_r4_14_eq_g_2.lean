-- Prove2me | solution 2 for OAI.SharpPlanar.CachedData.density1_r4_14_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:54:20.691982+00:00
-- url     : https://prove2.me/submissions/124f4a23-dde2-4a82-af31-36a2ea8a6506

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Definitions.hex_5e.hex_ec.Def_OAIQ098G404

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
theorem _root_.solution : ∀ k : Fin 16, density1Expr 4 14 k = density1_r4_14 k := by
  decide
end SharpPlanar.CachedData

end OAI
end
