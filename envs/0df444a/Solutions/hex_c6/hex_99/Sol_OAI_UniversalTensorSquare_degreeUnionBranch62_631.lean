-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_631
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T11:22:03.081519+00:00
-- url     : https://prove2.me/submissions/dc73883e-8275-4b63-a49d-1a406f0933ae

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_65.hex_77.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_632
import Theorems.hex_5c.hex_ea.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_633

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

lemma degreeUnionBranch62_634 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 25 6 degreeUnionState62_634 [6,9,10,12] = true := by
  decide +kernel

lemma degreeUnionBranch62_635 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 24 7 degreeUnionState62_635 [7,9,10,12] = true := by
  decide +kernel

lemma degreeUnionBranch62_636 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 23 8 degreeUnionState62_636 [8,9,10,12] = true := by
  decide +kernel

lemma degreeUnionBranch62_637 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 22 9 degreeUnionState62_637 [9,9,10,12] = true := by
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

lemma degreeUnionBranch62_631_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 31 9 degreeUnionState62_631 [9,10,12] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 9 at hb
  change 31 ≤ 10*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_632
  · exact degreeUnionBranch62_633
  · exact degreeUnionBranch62_634
  · exact degreeUnionBranch62_635
  · exact degreeUnionBranch62_636
  · exact degreeUnionBranch62_637

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_631_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_631_oai
