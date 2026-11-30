-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_638
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T11:27:16.480262+00:00
-- url     : https://prove2.me/submissions/6ff8e9ee-b59d-4187-8373-0a66e59b60d0

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_57.hex_b1.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_639
import Theorems.hex_81.hex_32.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_640
import Theorems.hex_b0.hex_84.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_641
import Theorems.hex_af.hex_81.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_642
import Theorems.hex_ba.hex_3e.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_643
import Theorems.hex_53.hex_53.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_644
import Theorems.hex_89.hex_0e.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_645
import Theorems.hex_25.hex_b6.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_646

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

lemma degreeUnionBranch62_638_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 30 10 degreeUnionState62_638 [10,10,12] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 10 at hb
  change 30 ≤ 10*a at hn
  have hlo : 3 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_639
  · exact degreeUnionBranch62_640
  · exact degreeUnionBranch62_641
  · exact degreeUnionBranch62_642
  · exact degreeUnionBranch62_643
  · exact degreeUnionBranch62_644
  · exact degreeUnionBranch62_645
  · exact degreeUnionBranch62_646

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_638_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_638_oai
