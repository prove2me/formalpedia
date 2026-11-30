-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg32331
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T02:03:38.663106+00:00
-- url     : https://prove2.me/submissions/c4d91f1f-57b9-406e-ac88-07ba10774bdf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bd.hex_99.Thm_OAI_UniversalTensorSquare_sg17195
import Theorems.hex_55.hex_c9.Thm_OAI_UniversalTensorSquare_sg20524

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes79
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 79. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg32331_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,10,8,8,6,4,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20524 sg17195

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg32331_oai := @OAI.UniversalTensorSquare.sg32331_oai
