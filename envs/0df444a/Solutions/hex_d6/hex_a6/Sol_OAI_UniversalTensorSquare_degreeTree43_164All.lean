-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree43_164All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:42:47.542204+00:00
-- url     : https://prove2.me/submissions/d9210158-b407-45e0-ba48-7936748fe760

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_c2.hex_a0.Def_OAIQ259US009
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_29.hex_22.Thm_OAI_UniversalTensorSquare_sg10268
import Theorems.hex_a6.hex_aa.Thm_OAI_UniversalTensorSquare_sg10300
import Theorems.hex_e0.hex_15.Thm_OAI_UniversalTensorSquare_sg10377
import Theorems.hex_e6.hex_02.Thm_OAI_UniversalTensorSquare_sg25759
import Theorems.hex_91.hex_dc.Thm_OAI_UniversalTensorSquare_sg25760
import Theorems.hex_0c.hex_6b.Thm_OAI_UniversalTensorSquare_sg25761
import Theorems.hex_77.hex_71.Thm_OAI_UniversalTensorSquare_sg25762
import Theorems.hex_eb.hex_40.Thm_OAI_UniversalTensorSquare_sg25763
import Theorems.hex_3c.hex_83.Thm_OAI_UniversalTensorSquare_sg25764
import Theorems.hex_39.hex_36.Thm_OAI_UniversalTensorSquare_sg25766
import Theorems.hex_35.hex_0c.Thm_OAI_UniversalTensorSquare_sg25767
import Theorems.hex_95.hex_3f.Thm_OAI_UniversalTensorSquare_sg25768
import Theorems.hex_24.hex_bb.Thm_OAI_UniversalTensorSquare_sg25770
import Theorems.hex_6d.hex_c9.Thm_OAI_UniversalTensorSquare_sg25771
import Theorems.hex_9d.hex_67.Thm_OAI_UniversalTensorSquare_sg25772
import Theorems.hex_16.hex_06.Thm_OAI_UniversalTensorSquare_sg8415
import Theorems.hex_34.hex_ce.Thm_OAI_UniversalTensorSquare_sg8418
import Theorems.hex_92.hex_dd.Thm_OAI_UniversalTensorSquare_sg8425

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

lemma sg25758 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,4,4,4,3,2,2,1,1] := by
  exact rowSquare_join (by decide) sg8418 sg10300

lemma sg25765 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,4,4,4,4,3,1,1] := by
  exact rowSquare_join (by decide) sg8425 sg10268

lemma sg25769 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,5,3,3,3,2,2,2,1] := by
  exact rowSquare_join (by decide) sg8415 sg10377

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

lemma degreeTree43_164All_oai : degreeTree43_164.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg25765,⟨sg25761,⟨sg25759,⟨sg25758,True.intro,True.intro⟩,⟨sg25760,True.intro,True.intro⟩⟩,⟨sg25763,⟨sg25762,True.intro,True.intro⟩,⟨sg25764,True.intro,True.intro⟩⟩⟩,⟨sg25769,⟨sg25767,⟨sg25766,True.intro,True.intro⟩,⟨sg25768,True.intro,True.intro⟩⟩,⟨sg25771,⟨sg25770,True.intro,True.intro⟩,⟨sg25772,True.intro,True.intro⟩⟩⟩⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree43_164All_oai := @OAI.UniversalTensorSquare.degreeTree43_164All_oai
