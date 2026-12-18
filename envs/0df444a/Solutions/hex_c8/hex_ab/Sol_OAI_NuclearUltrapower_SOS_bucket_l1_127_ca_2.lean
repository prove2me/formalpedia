-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.bucket_l1_127_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:57:48.533412+00:00
-- url     : https://prove2.me/submissions/daf385fb-d675-495e-82df-827a480965e1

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
theorem _root_.solution : intL1 (residualBucket 127) = 422209180 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
