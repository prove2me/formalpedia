-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_1097
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T05:38:13.717141+00:00
-- url     : https://prove2.me/submissions/21efe2a8-1eab-41a5-ab01-0600414955f0

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022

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

lemma degreeUnionBranch62_1097_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 28 11 degreeUnionState62_1097 [11,11,12] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_1097_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_1097_oai
