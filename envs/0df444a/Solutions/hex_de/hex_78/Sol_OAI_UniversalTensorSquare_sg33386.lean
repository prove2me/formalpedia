-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg33386
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T05:12:13.733864+00:00
-- url     : https://prove2.me/submissions/ad65c9ee-99b5-4223-9c0b-9e8dff4a3b05

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_49.hex_9f.Thm_OAI_UniversalTensorSquare_sg17268
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes82
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 82. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg33386_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,9,8,5,2,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20518 sg17268

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg33386_oai := @OAI.UniversalTensorSquare.sg33386_oai
