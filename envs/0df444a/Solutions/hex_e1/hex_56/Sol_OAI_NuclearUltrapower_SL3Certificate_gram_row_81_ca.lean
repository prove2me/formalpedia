-- Prove2me | solution 1 for OAI.NuclearUltrapower.SL3Certificate.gram_row_81_ca
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T13:12:13.223502+00:00
-- url     : https://prove2.me/submissions/7b60ab38-3d28-4d81-bab2-65972ee6a7c5

import Mathlib
import Definitions.hex_4d.hex_47.Def_OAIQ229C004
import Definitions.hex_19.hex_74.Def_OAIQ229C006

section
-- module Solutions.Q229_CA.NuclearUltrapower_SOSCertificate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/- Exact rational SOS data. All asserted computed identities reduce in the
   stock Lean kernel; the numerical program and these literals are untrusted. -/
namespace NuclearUltrapower.SL3Certificate
theorem gram_row_81_ca_oai : columns.map (dot q81) = g81 := by decide +kernel
end NuclearUltrapower.SL3Certificate
end

end OAI
end

theorem solution : type_of% @OAI.NuclearUltrapower.SL3Certificate.gram_row_81_ca_oai := @OAI.NuclearUltrapower.SL3Certificate.gram_row_81_ca_oai
