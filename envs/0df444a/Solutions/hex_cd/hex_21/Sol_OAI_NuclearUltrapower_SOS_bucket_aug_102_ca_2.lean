-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_aug_102_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:33:11.355116+00:00
-- url     : https://prove2.me/submissions/2c4c8747-36bd-42af-9180-a0012f339b1b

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
theorem _root_.solution : ((residualBucket 102).map Prod.snd).sum = 113079350 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
