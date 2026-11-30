-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg23533
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:38:10.135295+00:00
-- url     : https://prove2.me/submissions/ab6e3c54-c3b5-40f4-b13a-063efc87988e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a8.hex_62.Thm_OAI_UniversalTensorSquare_sg7809
import Theorems.hex_39.hex_2b.Thm_OAI_UniversalTensorSquare_sg8210

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes57
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 57. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg23533_oai : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [6,5,5,5,5,5,5,3,1,1] := by
  exact rowSquare_join (by decide) sg7809 sg8210

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg23533_oai := @OAI.UniversalTensorSquare.sg23533_oai
