-- Prove2me | solution 1 for OAI.SKRatio.Certificate.Data.J4K9.check_13
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T00:57:29.639647+00:00
-- url     : https://prove2.me/submissions/1ad6c1e5-319f-46aa-857a-3e6f72c389be

import Mathlib
import Definitions.hex_6b.hex_ce.Def_OAIQ024S011
import Definitions.hex_32.hex_d8.Def_OAIQ024S015
import Definitions.hex_b5.hex_a1.Def_OAIQ024S016

section
-- module Solutions.OAIQ024_SK.SKRatio_Certificates_ScalarDataJ4K9
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Real MeasureTheory
namespace SKRatio.Certificate.Data.J4K9

lemma check_13_oai : expression.check (-10+(13:ℚ)*(10*(1/20))) (1/20) 10 (blocks 13) = true := by decide +kernel

end SKRatio.Certificate.Data.J4K9

end

end OAI
end

theorem solution : type_of% @OAI.SKRatio.Certificate.Data.J4K9.check_13_oai := @OAI.SKRatio.Certificate.Data.J4K9.check_13_oai
