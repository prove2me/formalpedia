-- Prove2me | solution 1 for OAI.NuclearUltrapower.SOS.bucket_l1_15_ca
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T08:07:52.468953+00:00
-- url     : https://prove2.me/submissions/ecdacf34-02dc-4b2a-836c-d90bb31ba63c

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
theorem bucket_l1_15_ca_oai : intL1 (residualBucket 15) = 314877540 := by decide +kernel
end NuclearUltrapower.SOS
end

end OAI
end

theorem solution : type_of% @OAI.NuclearUltrapower.SOS.bucket_l1_15_ca_oai := @OAI.NuclearUltrapower.SOS.bucket_l1_15_ca_oai
