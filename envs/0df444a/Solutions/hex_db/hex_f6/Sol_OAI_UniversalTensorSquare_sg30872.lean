-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg30872
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T03:13:02.485695+00:00
-- url     : https://prove2.me/submissions/bb517c85-6a6e-4a5c-9d50-7aed31db3f95

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_9e.Thm_OAI_UniversalTensorSquare_sg11469
import Theorems.hex_f9.hex_6d.Thm_OAI_UniversalTensorSquare_sg6994

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes75
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 75. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg30872_oai : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,5,3,2,2,2,2,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg6994 sg11469

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg30872_oai := @OAI.UniversalTensorSquare.sg30872_oai
