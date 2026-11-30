-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg33896
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T09:30:40.074211+00:00
-- url     : https://prove2.me/submissions/c1eef52e-981d-44ee-b689-4a5387958e73

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_73.hex_5f.Thm_OAI_UniversalTensorSquare_sg16230
import Theorems.hex_88.hex_e9.Thm_OAI_UniversalTensorSquare_sg20739

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes83
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 83. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg33896_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,6,4,4,4,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20739 sg16230

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg33896_oai := @OAI.UniversalTensorSquare.sg33896_oai
