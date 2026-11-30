-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_264
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T02:39:43.673115+00:00
-- url     : https://prove2.me/submissions/fe6a68ae-abe3-482a-bf81-dce177f7d64f

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeLeaves43
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Leaves 43. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch43_264_oai : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 7 13 15 degreeUnionState43_264 [15,15] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch43_264_oai := @OAI.UniversalTensorSquare.degreeUnionBranch43_264_oai
