-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg33377
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T05:11:54.528145+00:00
-- url     : https://prove2.me/submissions/c9ec95f4-f21a-479a-8c79-e6acb350244f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_46.Thm_OAI_UniversalTensorSquare_sg17277
import Theorems.hex_0e.hex_c6.Thm_OAI_UniversalTensorSquare_sg20512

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

lemma sg33377_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,9,8,4,2,2,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20512 sg17277

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg33377_oai := @OAI.UniversalTensorSquare.sg33377_oai
