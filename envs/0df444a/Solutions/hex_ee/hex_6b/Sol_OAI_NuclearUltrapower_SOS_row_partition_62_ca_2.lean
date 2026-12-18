-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_partition_62_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:03:32.897134+00:00
-- url     : https://prove2.me/submissions/8f8e6f88-a51e-4278-9dcb-32c400cdc101

import Mathlib
import Definitions.hex_70.hex_9a.Def_OAIQ229C014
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
theorem _root_.solution : normalize matLe residualRow62 = normalize matLe rowBuckets62.flatten := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
