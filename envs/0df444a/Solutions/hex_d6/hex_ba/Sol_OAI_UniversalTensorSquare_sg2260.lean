-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg2260
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-14T05:47:45.020698+00:00
-- url     : https://prove2.me/submissions/385d2f8d-c5ae-4b7c-92d2-28a615387c69

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_85.hex_74.Thm_OAI_UniversalTensorSquare_sg1753

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes4
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 4. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg2260_oai : RowSquare [7,1,1,1,1,1,1] [3,2,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg0 sg1753

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg2260_oai := @OAI.UniversalTensorSquare.sg2260_oai
