-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_1127
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T05:58:37.501699+00:00
-- url     : https://prove2.me/submissions/bf333b50-581e-40b0-80ac-a68b07e80e1b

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

lemma degreeUnionBranch62_1127_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 37 4 degreeUnionState62_1127 [4,8,13] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_1127_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_1127_oai
