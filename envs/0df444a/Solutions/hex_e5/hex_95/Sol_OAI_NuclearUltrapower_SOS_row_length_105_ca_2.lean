-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_105_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:31:53.395283+00:00
-- url     : https://prove2.me/submissions/044fa11e-2f3a-4de4-a1e3-944df8a8e9ab

import Mathlib
import Definitions.hex_09.hex_1f.Def_OAIQ229C020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem _root_.solution : rowBuckets105.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
