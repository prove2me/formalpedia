-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_1068
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T05:37:27.024322+00:00
-- url     : https://prove2.me/submissions/d2675919-0678-43c9-806e-16d9f4a4475f

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_46.hex_be.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1069
import Theorems.hex_df.hex_d7.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1070
import Theorems.hex_c5.hex_ef.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1071
import Theorems.hex_79.hex_d3.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1073
import Theorems.hex_c7.hex_54.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1080
import Theorems.hex_9e.hex_69.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1088
import Theorems.hex_e1.hex_a5.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1097

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeLeaves62
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Leaves 62. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch62_1072 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 32 7 degreeUnionState62_1072 [7,11,12] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Support_SplitUnionRowChecker
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Split Union Row Checker. -/

section

namespace UniversalTensorSquare

lemma checkRegionPrefixes_step (P : List ℕ → Bool) (k n upper : ℕ)
    (regions : List PrefixRegion) (pref : List ℕ)
    (hc : ∀ a, max 1 (n/(k+1)) ≤ a → a ≤ min n upper → n ≤ (k+1)*a →
      checkRegionPrefixes P k (n-a) a
        (nextRegions a (liveRegions (k+1) n upper regions)) (a::pref) = true) :
    checkRegionPrefixes P (k+1) n upper regions pref = true := by
  rw [checkRegionPrefixes]
  split_ifs with hnone
  · rfl
  · apply List.all_eq_true.mpr
    intro a ha
    have ha' := List.mem_range'_1.mp ha
    split_ifs with hn
    · apply hc a ha'.1 ?_ hn
      omega
    · rfl

end UniversalTensorSquare
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeRegions62
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Regions 62. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch62_1068_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 12 39 11 degreeUnionState62_1068 [11,12] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 11 at hb
  change 39 ≤ 12*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_1069
  · exact degreeUnionBranch62_1070
  · exact degreeUnionBranch62_1071
  · exact degreeUnionBranch62_1072
  · exact degreeUnionBranch62_1073
  · exact degreeUnionBranch62_1080
  · exact degreeUnionBranch62_1088
  · exact degreeUnionBranch62_1097

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_1068_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_1068_oai
