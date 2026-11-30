-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg39059
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T13:43:16.3611+00:00
-- url     : https://prove2.me/submissions/9572c3ea-d3cf-448d-afe6-b948b7e5f0de

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_2e.hex_c7.Thm_OAI_UniversalTensorSquare_sg241
import Theorems.hex_43.hex_59.Thm_OAI_UniversalTensorSquare_sg616
import Theorems.hex_2d.hex_46.Thm_OAI_UniversalTensorSquare_sg997
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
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

lemma sg2337 : RowSquare [7,4,1,1] [3,3,3,3,1] := by
  exact rowSquare_join (by decide) sg13 sg616

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes26
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 26. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg11176 : RowSquare [5,4,2,2,2,1,1,1,1,1,1,1,1] [5,4,4,4,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg997 sg2337

end UniversalTensorSquare
end
end

end OAI
end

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

lemma sg18574 : RowSquare [7,6,3,3,3,2,1,1,1,1,1,1,1] [9,8,4,4,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg241 sg11176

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

lemma sg39059_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,7,7,5,4,4,3,3,2,2,1,1] := by
  exact rowSquare_join (by decide) sg20316 sg18574

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg39059_oai := @OAI.UniversalTensorSquare.sg39059_oai
