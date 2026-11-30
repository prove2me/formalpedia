-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg40592
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T15:44:19.879471+00:00
-- url     : https://prove2.me/submissions/40c573c5-9721-432a-b718-9fc299948a5d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_94.hex_fe.Thm_OAI_UniversalTensorSquare_sg18701
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Definitions.hex_62.hex_e8.Def_OAIQ259US001

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes100
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 100. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg40592_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,7,6,5,5,2,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg20316 sg18701

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg40592_oai := @OAI.UniversalTensorSquare.sg40592_oai
