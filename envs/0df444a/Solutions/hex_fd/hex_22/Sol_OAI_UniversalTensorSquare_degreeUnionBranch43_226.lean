-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_226
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T02:30:14.707083+00:00
-- url     : https://prove2.me/submissions/492bf296-0da1-45cb-8597-809bd2d6cee1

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

lemma degreeUnionBranch43_226_oai : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 7 21 10 degreeUnionState43_226 [10,12] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch43_226_oai := @OAI.UniversalTensorSquare.degreeUnionBranch43_226_oai
