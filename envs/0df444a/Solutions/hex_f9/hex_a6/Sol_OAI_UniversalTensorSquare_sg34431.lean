-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg34431
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T11:40:04.819734+00:00
-- url     : https://prove2.me/submissions/6ec93ac1-fc3c-4180-bb9f-9202a377ed95

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_80.hex_0e.Thm_OAI_UniversalTensorSquare_sg17310
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes84
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 84. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg34431_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,9,8,4,2,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20518 sg17310

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg34431_oai := @OAI.UniversalTensorSquare.sg34431_oai
