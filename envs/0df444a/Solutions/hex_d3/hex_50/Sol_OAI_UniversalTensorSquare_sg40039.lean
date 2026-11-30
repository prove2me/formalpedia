-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg40039
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T15:00:42.799665+00:00
-- url     : https://prove2.me/submissions/f81b051a-2c02-449e-a960-f05eb148f8a8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_75.hex_84.Thm_OAI_UniversalTensorSquare_sg1232
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_35.hex_48.Thm_OAI_UniversalTensorSquare_sg2251
import Theorems.hex_f7.hex_de.Thm_OAI_UniversalTensorSquare_sg295
import Theorems.hex_82.hex_af.Thm_OAI_UniversalTensorSquare_sg313
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998
import Definitions.hex_62.hex_e8.Def_OAIQ259US001
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes7
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 7. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg3503 : RowSquare [7,4,3,1] [3,3,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg17 sg1232

end UniversalTensorSquare
end
end

end OAI
end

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

lemma sg4360 : RowSquare [8,2,2,2,2] [4,4,2,2,2,2] := by
  exact rowSquare_join (by decide) sg313 sg313

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes27
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 27. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg11426 : RowSquare [7,5,1,1,1,1,1,1,1,1,1,1,1] [3,3,2,2,2,2,2,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg998 sg2251

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes39
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 39. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg16170 : RowSquare [5,5,4,3,3,2,1,1,1,1,1,1,1,1,1] [7,7,3,3,3,3,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg3503 sg4360

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes50
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 50. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg20816 : RowSquare [10,8,2,2,1,1,1,1,1,1,1,1,1] [5,5,3,3,3,3,2,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg295 sg11426

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes98
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 98. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg40039_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,6,6,6,6,3,3,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg20816 sg16170

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg40039_oai := @OAI.UniversalTensorSquare.sg40039_oai
