-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_l1_101_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:09:04.620882+00:00
-- url     : https://prove2.me/submissions/d9ea099c-ee90-4da1-9dc5-9d89b2518121

import Mathlib
import Definitions.hex_4f.hex_c0.Def_OAIQ229C027

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

attribute [-instance] _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem _root_.solution : intL1 (residualBucket 101) = 271363160 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
