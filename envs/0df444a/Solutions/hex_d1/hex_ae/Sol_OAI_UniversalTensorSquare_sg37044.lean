-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg37044
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T06:43:30.986204+00:00
-- url     : https://prove2.me/submissions/769acb81-ef12-4d81-b4c1-792072b2c2f3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_95.hex_7a.Thm_OAI_UniversalTensorSquare_sg19321
import Theorems.hex_62.hex_fc.Thm_OAI_UniversalTensorSquare_sg19618
import Theorems.hex_14.hex_3a.Thm_OAI_UniversalTensorSquare_sg46
import Theorems.hex_b4.hex_5b.Thm_OAI_UniversalTensorSquare_sg92
import Theorems.hex_ea.hex_21.Thm_OAI_UniversalTensorSquare_sgCert17

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes91
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 91. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg37044_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,8,5,3,3,2,2,1,1] := by
  exact rowSquare_join (by decide) sg19618 sg19321

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg37044_oai := @OAI.UniversalTensorSquare.sg37044_oai
