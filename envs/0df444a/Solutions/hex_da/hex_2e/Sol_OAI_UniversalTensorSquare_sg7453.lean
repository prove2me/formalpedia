-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg7453
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T21:41:03.446452+00:00
-- url     : https://prove2.me/submissions/7ce1796e-43e1-42c9-9db6-8d215ba8fb93

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_1b.Thm_OAI_UniversalTensorSquare_sg1756
import Theorems.hex_17.hex_fd.Thm_OAI_UniversalTensorSquare_sg334

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes17
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 17. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg7453_oai : RowSquare [6,4,2,2,1,1,1,1,1,1] [4,4,4,3,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg334 sg1756

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg7453_oai := @OAI.UniversalTensorSquare.sg7453_oai
