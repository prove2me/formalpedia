-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg4308
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T20:03:16.994552+00:00
-- url     : https://prove2.me/submissions/6bc07092-9d2a-4ccf-973d-3863ddc95332

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_18.hex_a0.Thm_OAI_UniversalTensorSquare_sg814
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes9
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 9. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg4308_oai : RowSquare [7,4,2,1,1,1] [4,4,2,2,2,2] := by
  exact rowSquare_join (by decide) sg74 sg814

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg4308_oai := @OAI.UniversalTensorSquare.sg4308_oai
