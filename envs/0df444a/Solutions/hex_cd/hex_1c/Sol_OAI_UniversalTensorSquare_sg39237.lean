-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg39237
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T13:55:44.969207+00:00
-- url     : https://prove2.me/submissions/7f14c7ed-4c98-42f4-b597-18d6d3d8f7b5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_4b.hex_71.Thm_OAI_UniversalTensorSquare_sg8052
import Theorems.hex_22.hex_19.Thm_OAI_UniversalTensorSquare_sg839
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes45
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 45. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg18588 : RowSquare [7,6,3,3,3,2,1,1,1,1,1,1,1] [9,8,5,3,3,2,1] := by
  exact rowSquare_join (by decide) sg839 sg8052

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes96
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 96. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg39237_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,6,6,5,4,2,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg20316 sg18588

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg39237_oai := @OAI.UniversalTensorSquare.sg39237_oai
