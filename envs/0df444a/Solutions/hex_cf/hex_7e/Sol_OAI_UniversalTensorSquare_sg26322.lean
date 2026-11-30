-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg26322
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:12:23.256126+00:00
-- url     : https://prove2.me/submissions/eeb2a29e-ec02-4de7-adf4-0d3f3a658926

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_9e.Thm_OAI_UniversalTensorSquare_sg11469
import Theorems.hex_a6.hex_b7.Thm_OAI_UniversalTensorSquare_sg6944

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes64
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 64. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg26322_oai : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,3,3,2,2,2,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg6944 sg11469

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg26322_oai := @OAI.UniversalTensorSquare.sg26322_oai
