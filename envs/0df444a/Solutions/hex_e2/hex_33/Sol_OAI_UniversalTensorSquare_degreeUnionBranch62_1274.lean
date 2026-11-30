-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_1274
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T07:07:33.268233+00:00
-- url     : https://prove2.me/submissions/7036c2e1-b3dd-4eac-8854-93e55eb94bf2

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_07.hex_a8.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1275
import Theorems.hex_44.hex_20.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1276
import Theorems.hex_7e.hex_69.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1277
import Theorems.hex_ce.hex_0b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1279
import Theorems.hex_22.hex_c8.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1286
import Theorems.hex_c5.hex_48.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1294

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

lemma degreeUnionBranch62_1278 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 31 7 degreeUnionState62_1278 [7,10,14] = true := by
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

lemma degreeUnionBranch62_1274_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 12 38 10 degreeUnionState62_1274 [10,14] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 10 at hb
  change 38 ≤ 12*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_1275
  · exact degreeUnionBranch62_1276
  · exact degreeUnionBranch62_1277
  · exact degreeUnionBranch62_1278
  · exact degreeUnionBranch62_1279
  · exact degreeUnionBranch62_1286
  · exact degreeUnionBranch62_1294

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_1274_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_1274_oai
