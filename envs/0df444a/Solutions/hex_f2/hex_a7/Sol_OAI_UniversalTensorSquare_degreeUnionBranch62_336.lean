-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_336
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T09:26:21.541291+00:00
-- url     : https://prove2.me/submissions/aba3cfe5-1de9-463a-92ee-941aa0c4d63c

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_db.hex_48.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_337
import Theorems.hex_9f.hex_3d.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_338
import Theorems.hex_16.hex_f5.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_339
import Theorems.hex_c0.hex_28.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_340
import Theorems.hex_a5.hex_92.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_345
import Theorems.hex_b4.hex_08.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_351
import Theorems.hex_82.hex_2a.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_358
import Theorems.hex_01.hex_9a.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_359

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

lemma degreeUnionBranch62_336_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 38 11 degreeUnionState62_336 [11,13] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 11 at hb
  change 38 ≤ 10*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_337
  · exact degreeUnionBranch62_338
  · exact degreeUnionBranch62_339
  · exact degreeUnionBranch62_340
  · exact degreeUnionBranch62_345
  · exact degreeUnionBranch62_351
  · exact degreeUnionBranch62_358
  · exact degreeUnionBranch62_359

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_336_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_336_oai
