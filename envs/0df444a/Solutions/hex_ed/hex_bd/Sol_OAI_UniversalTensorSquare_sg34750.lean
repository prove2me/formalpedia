-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg34750
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T10:17:09.81132+00:00
-- url     : https://prove2.me/submissions/7ea33f97-bdc8-4211-aae3-2cbc559208ce

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_77.hex_3b.Thm_OAI_UniversalTensorSquare_sg17327
import Theorems.hex_6c.hex_c0.Thm_OAI_UniversalTensorSquare_sg20510

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes85
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 85. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg34750_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,6,6,5,3,2,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20510 sg17327

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg34750_oai := @OAI.UniversalTensorSquare.sg34750_oai
