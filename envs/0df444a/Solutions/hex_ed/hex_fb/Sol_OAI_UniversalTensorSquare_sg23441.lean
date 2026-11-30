-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg23441
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:20:43.267203+00:00
-- url     : https://prove2.me/submissions/e7f1824d-cb5d-445a-a181-ff1088f56f7d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ad.hex_3e.Thm_OAI_UniversalTensorSquare_sg6225
import Theorems.hex_53.hex_3b.Thm_OAI_UniversalTensorSquare_sg7491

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

lemma sg23441_oai : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,4,3,2,2,2,2,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg6225 sg7491

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg23441_oai := @OAI.UniversalTensorSquare.sg23441_oai
