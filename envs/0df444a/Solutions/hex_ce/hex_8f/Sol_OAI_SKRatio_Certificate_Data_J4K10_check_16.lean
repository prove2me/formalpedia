-- Prove2me | solution 1 for OAI.SKRatio.Certificate.Data.J4K10.check_16
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-30T23:48:50.76506+00:00
-- url     : https://prove2.me/submissions/aeacb119-bf46-46c8-b774-8a8917542d04

import Mathlib
import Definitions.hex_b5.hex_a1.Def_OAIQ024S016

section
-- module Solutions.OAIQ024_SK.SKRatio_Certificates_ScalarDataJ4K10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Real MeasureTheory
namespace SKRatio.Certificate.Data.J4K10

lemma check_16_oai : expression.check (-10+(16:ℚ)*(10*(1/20))) (1/20) 10 (blocks 16) = true := by decide +kernel

end SKRatio.Certificate.Data.J4K10

end

end OAI
end

theorem solution : type_of% @OAI.SKRatio.Certificate.Data.J4K10.check_16_oai := @OAI.SKRatio.Certificate.Data.J4K10.check_16_oai
