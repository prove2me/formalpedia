-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_aug_127_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:56.555565+00:00
-- url     : https://prove2.me/submissions/b2354dae-04e6-46a6-9fcd-9ef59bbdb76b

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
theorem _root_.solution : ((residualBucket 127).map Prod.snd).sum = -95834160 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
