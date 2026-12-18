-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_l1_113_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:58:50.528743+00:00
-- url     : https://prove2.me/submissions/31f28865-b4b2-4a61-a84f-8abe5a618cd7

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
theorem _root_.solution : intL1 (residualBucket 113) = 289419120 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
