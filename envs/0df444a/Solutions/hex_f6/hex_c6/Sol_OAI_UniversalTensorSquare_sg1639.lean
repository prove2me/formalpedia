-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg1639
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T22:31:12.461875+00:00
-- url     : https://prove2.me/submissions/2115055a-9db2-49ff-abc1-ff0eb33699dc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178
import Theorems.hex_ed.hex_c9.Thm_OAI_UniversalTensorSquare_sg36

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

lemma sg1639_oai : RowSquare [4,3,1,1,1,1,1] [4,3,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg36 sg178

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg1639_oai := @OAI.UniversalTensorSquare.sg1639_oai
