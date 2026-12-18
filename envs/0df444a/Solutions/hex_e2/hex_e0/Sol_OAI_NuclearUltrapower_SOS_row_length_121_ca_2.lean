-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.row_length_121_ca
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:27:40.03818+00:00
-- url     : https://prove2.me/submissions/3189ef8b-09b0-4aa2-9608-da0773119fdb

import Mathlib
import Definitions.hex_e3.hex_c1.Def_OAIQ229C013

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
theorem _root_.solution : rowBuckets121.length = 128 := by
  decide
end NuclearUltrapower.SOS
end

end OAI
end
