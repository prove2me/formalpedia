-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg36109
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T12:47:06.275962+00:00
-- url     : https://prove2.me/submissions/8608d5be-17c3-47a0-9cea-57a8f07ab3fa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_c6.Thm_OAI_UniversalTensorSquare_sg17231
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes88
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 88. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg36109_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,7,7,7,5,3,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20529 sg17231

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg36109_oai := @OAI.UniversalTensorSquare.sg36109_oai
