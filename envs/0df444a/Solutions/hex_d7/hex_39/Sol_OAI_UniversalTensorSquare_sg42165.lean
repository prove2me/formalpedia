-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg42165
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T18:36:13.78419+00:00
-- url     : https://prove2.me/submissions/16bf6c23-5d65-4aa9-9bc1-a312168cb911

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_37.hex_18.Thm_OAI_UniversalTensorSquare_sg1033
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178
import Theorems.hex_80.hex_1f.Thm_OAI_UniversalTensorSquare_sg18909
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupLocalLeaves
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Local Leaves. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg208 : RowSquare [4,3] [3,2,1,1] := by
  exact rowSquare_short 3 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 2. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg1520 : RowSquare [7,2,1,1] [3,3,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg17 sg178

end UniversalTensorSquare
end
end

end OAI
end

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

lemma sg2413 : RowSquare [8,3,1,1] [4,3,2,2,2] := by
  exact rowSquare_join (by decide) sg5 sg1033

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

lemma sg11656 : RowSquare [4,4,2,2,2,1,1,1,1,1,1,1,1,1,1] [7,6,3,3,3,1,1] := by
  exact rowSquare_join (by decide) sg1520 sg2413

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes48
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 48. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg20118 : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [10,8,4,4,3,1,1] := by
  exact rowSquare_join (by decide) sg208 sg11656

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes104
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 104. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg42165_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,7,7,6,4,3,2,2,2,2,2,1] := by
  exact rowSquare_join (by decide) sg18909 sg20118

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg42165_oai := @OAI.UniversalTensorSquare.sg42165_oai
