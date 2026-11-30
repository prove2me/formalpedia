-- Prove2me | solution 1 for OAI.NuclearUltrapower.SOS.row_length_105_ca
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T19:16:34.57827+00:00
-- url     : https://prove2.me/submissions/7dccc979-6bf3-412b-a552-d570de710993

import Mathlib
import Definitions.hex_09.hex_1f.Def_OAIQ229C020

section
-- module Solutions.Q229_CA.NuclearUltrapower_SOSResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS
theorem row_length_105_ca_oai : rowBuckets105.length = 128 := by decide +kernel
end NuclearUltrapower.SOS
end

end OAI
end

theorem solution : type_of% @OAI.NuclearUltrapower.SOS.row_length_105_ca_oai := @OAI.NuclearUltrapower.SOS.row_length_105_ca_oai
