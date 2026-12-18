-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_partition_30_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:13:06.902173+00:00
-- url     : https://prove2.me/submissions/90701774-601e-4d5e-8521-394f485b5af3

import Mathlib
import Definitions.hex_e3.hex_f2.Def_OAIQ229C015
import Definitions.hex_a4.hex_22.Def_OAIQ229C021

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
theorem _root_.solution : normalize matLe residualRow30 = normalize matLe rowBuckets30.flatten := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
