-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_partition_10_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:00:16.826383+00:00
-- url     : https://prove2.me/submissions/6714c544-accd-4516-9233-bc4a0276ac92

import Mathlib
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
theorem _root_.solution : normalize matLe residualRow10 = normalize matLe rowBuckets10.flatten := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
