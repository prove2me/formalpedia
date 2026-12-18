-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_partition_18_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:58:51.311902+00:00
-- url     : https://prove2.me/submissions/9df1c345-fc97-463d-a0a8-5b3cb6192071

import Mathlib
import Definitions.hex_e3.hex_c1.Def_OAIQ229C013
import Definitions.hex_e3.hex_f2.Def_OAIQ229C015

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

attribute [-instance] _root_.OAI.CoarseAssembly.baseUnionDecidableEq _root_.OAI.CoarseAssembly.vertexUnionDecidableEq _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem _root_.solution : normalize matLe residualRow18 = normalize matLe rowBuckets18.flatten := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
