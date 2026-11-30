-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_703
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T11:49:26.825918+00:00
-- url     : https://prove2.me/submissions/5f2047d1-5af2-4fd1-b527-137a2b941f99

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

lemma degreeUnionBranch62_703_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 20 9 degreeUnionState62_703 [9,9,12,12] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_703_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_703_oai
