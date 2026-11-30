-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg39869
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T18:05:51.182182+00:00
-- url     : https://prove2.me/submissions/e429942b-5dfc-43f1-9b4f-55b9dc2fb45d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_4b.Thm_OAI_UniversalTensorSquare_sg16333
import Theorems.hex_00.hex_c7.Thm_OAI_UniversalTensorSquare_sg20716

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes98
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 98. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg39869_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,8,8,4,4,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20716 sg16333

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg39869_oai := @OAI.UniversalTensorSquare.sg39869_oai
