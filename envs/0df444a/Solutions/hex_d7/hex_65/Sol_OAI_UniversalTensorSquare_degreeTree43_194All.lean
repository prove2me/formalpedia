-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree43_194All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T23:40:29.568144+00:00
-- url     : https://prove2.me/submissions/4cc6ccfd-3998-44ac-be99-a54d2d9c758e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_c2.hex_a0.Def_OAIQ259US009
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001
import Theorems.hex_91.hex_fa.Thm_OAI_UniversalTensorSquare_sg10280
import Theorems.hex_c3.hex_7b.Thm_OAI_UniversalTensorSquare_sg10676
import Theorems.hex_ee.hex_d8.Thm_OAI_UniversalTensorSquare_sg1327
import Theorems.hex_df.hex_65.Thm_OAI_UniversalTensorSquare_sg26146
import Theorems.hex_73.hex_76.Thm_OAI_UniversalTensorSquare_sg26151
import Theorems.hex_da.hex_88.Thm_OAI_UniversalTensorSquare_sg26152
import Theorems.hex_2b.hex_84.Thm_OAI_UniversalTensorSquare_sg26153
import Theorems.hex_ab.hex_66.Thm_OAI_UniversalTensorSquare_sg26154
import Theorems.hex_de.hex_de.Thm_OAI_UniversalTensorSquare_sg26156
import Theorems.hex_62.hex_52.Thm_OAI_UniversalTensorSquare_sg26158
import Theorems.hex_da.hex_23.Thm_OAI_UniversalTensorSquare_sg26159
import Theorems.hex_12.hex_e7.Thm_OAI_UniversalTensorSquare_sg6915
import Theorems.hex_f1.hex_b4.Thm_OAI_UniversalTensorSquare_sg808
import Theorems.hex_49.hex_88.Thm_OAI_UniversalTensorSquare_sg8350
import Theorems.hex_92.hex_dd.Thm_OAI_UniversalTensorSquare_sg8425
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_ea.hex_b2.Thm_OAI_UniversalTensorSquare_sg8430
import Theorems.hex_51.hex_26.Thm_OAI_UniversalTensorSquare_sg8730
import Theorems.hex_da.hex_50.Thm_OAI_UniversalTensorSquare_sg9493
import Theorems.hex_c4.hex_4d.Thm_OAI_UniversalTensorSquare_sg9551

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes15
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 15. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg6919 : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [4,4,4,4,4] := by
  exact rowSquare_join (by decide) sg1001 sg1001

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes24
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 24. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg10278 : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,4,4,3,2,2,1] := by
  exact rowSquare_join (by decide) sg1 sg6915

lemma sg10284 : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,4,4,4,4] := by
  exact rowSquare_join (by decide) sg1 sg6919

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 20. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg8721 : RowSquare [6,6,2,1,1,1,1,1,1,1] [3,3,3,3,2,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg808 sg1327

end UniversalTensorSquare
end
end

end OAI
end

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

lemma sg26147 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,6,5,4,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg8721 sg9551

lemma sg26148 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,6,5,4,2,1,1,1] := by
  exact rowSquare_join (by decide) sg8427 sg10280

lemma sg26149 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,6,5,4,2,2,1] := by
  exact rowSquare_join (by decide) sg8350 sg10676

lemma sg26150 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,6,5,4,3,1,1] := by
  exact rowSquare_join (by decide) sg8430 sg10278

lemma sg26155 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,6,6,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg8425 sg10284

lemma sg26157 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,6,6,3,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg8730 sg9493

lemma sg26160 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,6,6,4,1,1,1,1] := by
  exact rowSquare_join (by decide) sg8429 sg10280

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

lemma degreeTree43_194All_oai : degreeTree43_194.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg26153,⟨sg26149,⟨sg26147,⟨sg26146,True.intro,True.intro⟩,⟨sg26148,True.intro,True.intro⟩⟩,⟨sg26151,⟨sg26150,True.intro,True.intro⟩,⟨sg26152,True.intro,True.intro⟩⟩⟩,⟨sg26157,⟨sg26155,⟨sg26154,True.intro,True.intro⟩,⟨sg26156,True.intro,True.intro⟩⟩,⟨sg26159,⟨sg26158,True.intro,True.intro⟩,⟨sg26160,True.intro,True.intro⟩⟩⟩⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree43_194All_oai := @OAI.UniversalTensorSquare.degreeTree43_194All_oai
