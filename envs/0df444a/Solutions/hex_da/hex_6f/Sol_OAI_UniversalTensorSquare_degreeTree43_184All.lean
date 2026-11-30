-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree43_184All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:51:22.645701+00:00
-- url     : https://prove2.me/submissions/10408130-47f3-4778-bfa1-e3ef21dbcb6c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_c2.hex_a0.Def_OAIQ259US009
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_30.hex_b8.Thm_OAI_UniversalTensorSquare_sg26000
import Theorems.hex_8d.hex_eb.Thm_OAI_UniversalTensorSquare_sg26001
import Theorems.hex_31.hex_e2.Thm_OAI_UniversalTensorSquare_sg26002
import Theorems.hex_15.hex_92.Thm_OAI_UniversalTensorSquare_sg26003
import Theorems.hex_cd.hex_54.Thm_OAI_UniversalTensorSquare_sg26004
import Theorems.hex_ef.hex_13.Thm_OAI_UniversalTensorSquare_sg26005
import Theorems.hex_bd.hex_cb.Thm_OAI_UniversalTensorSquare_sg26007
import Theorems.hex_d1.hex_db.Thm_OAI_UniversalTensorSquare_sg26008
import Theorems.hex_f7.hex_a7.Thm_OAI_UniversalTensorSquare_sg26009
import Theorems.hex_e4.hex_a0.Thm_OAI_UniversalTensorSquare_sg26010
import Theorems.hex_c3.hex_da.Thm_OAI_UniversalTensorSquare_sg26011
import Theorems.hex_d8.hex_08.Thm_OAI_UniversalTensorSquare_sg26012
import Theorems.hex_73.hex_c7.Thm_OAI_UniversalTensorSquare_sg26013
import Theorems.hex_65.hex_76.Thm_OAI_UniversalTensorSquare_sg26014
import Theorems.hex_26.hex_1e.Thm_OAI_UniversalTensorSquare_sg26015
import Theorems.hex_51.hex_a4.Thm_OAI_UniversalTensorSquare_sg8798
import Theorems.hex_6a.hex_7e.Thm_OAI_UniversalTensorSquare_sg9220

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes63
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 63. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg26006 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,4,4,4,3,2,2,1] := by
  exact rowSquare_join (by decide) sg8798 sg9220

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeTreeProof43
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Tree Proof 43. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeTree43_184All_oai : degreeTree43_184.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg26008,⟨sg26004,⟨sg26002,⟨sg26001,⟨sg26000,True.intro,True.intro⟩,True.intro⟩,⟨sg26003,True.intro,True.intro⟩⟩,⟨sg26006,⟨sg26005,True.intro,True.intro⟩,⟨sg26007,True.intro,True.intro⟩⟩⟩,⟨sg26012,⟨sg26010,⟨sg26009,True.intro,True.intro⟩,⟨sg26011,True.intro,True.intro⟩⟩,⟨sg26014,⟨sg26013,True.intro,True.intro⟩,⟨sg26015,True.intro,True.intro⟩⟩⟩⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree43_184All_oai := @OAI.UniversalTensorSquare.degreeTree43_184All_oai
