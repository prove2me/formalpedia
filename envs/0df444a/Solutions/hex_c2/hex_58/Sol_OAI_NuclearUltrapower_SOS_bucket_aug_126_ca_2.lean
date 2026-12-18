-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_aug_126_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:59:26.316587+00:00
-- url     : https://prove2.me/submissions/9f27c9f5-2f03-4571-a5d8-571b1e1c7ed5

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
theorem _root_.solution : ((residualBucket 126).map Prod.snd).sum = 145542560 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
