-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch39_289
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T02:01:24.959074+00:00
-- url     : https://prove2.me/submissions/37ffda18-d2fa-4a08-bc78-e283976cd9d3

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeLeaves39
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Leaves 39. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch39_289_oai : checkRegionPrefixes (quickResidual 6 9 degreeQs39 degreeTree39) 9 19 20 degreeUnionState39_289 [20] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch39_289_oai := @OAI.UniversalTensorSquare.degreeUnionBranch39_289_oai
