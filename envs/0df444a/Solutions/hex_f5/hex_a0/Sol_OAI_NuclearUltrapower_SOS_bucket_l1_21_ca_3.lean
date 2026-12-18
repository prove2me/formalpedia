-- Prove2me | solution 3 for OAI.NuclearUltrapower.SOS.bucket_l1_21_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:09:11.17664+00:00
-- url     : https://prove2.me/submissions/4880b71b-6efe-426c-af30-c7ea69b77371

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
theorem _root_.solution : intL1 (residualBucket 21) = 267056720 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
