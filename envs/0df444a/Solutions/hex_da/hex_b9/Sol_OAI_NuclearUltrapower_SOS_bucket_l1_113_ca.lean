-- Prove2me | solution 1 for OAI.NuclearUltrapower.SOS.bucket_l1_113_ca
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T08:10:57.697198+00:00
-- url     : https://prove2.me/submissions/4d1dfe36-4c00-41fe-aaa0-118990a50876

import Mathlib
import Definitions.hex_4f.hex_c0.Def_OAIQ229C027

section
-- module Solutions.Q229_CA.NuclearUltrapower_SOSResidual
attribute [-instance] _root_.OAI.NuclearUltrapower.strongDualInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem bucket_l1_113_ca_oai : intL1 (residualBucket 113) = 289419120 := by decide +kernel
end NuclearUltrapower.SOS
end

end OAI
end

theorem solution : type_of% @OAI.NuclearUltrapower.SOS.bucket_l1_113_ca_oai := @OAI.NuclearUltrapower.SOS.bucket_l1_113_ca_oai
