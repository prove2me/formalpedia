-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg7853
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T21:53:28.189659+00:00
-- url     : https://prove2.me/submissions/c999d4c7-2527-4dcd-8d01-c54eebfcf0d0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_37.hex_51.Thm_OAI_UniversalTensorSquare_sg771
import Theorems.hex_05.hex_13.Thm_OAI_UniversalTensorSquare_sg789

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 18. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg7853_oai : RowSquare [6,6,2,2,2,2] [5,2,2,1,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg771 sg789

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg7853_oai := @OAI.UniversalTensorSquare.sg7853_oai
