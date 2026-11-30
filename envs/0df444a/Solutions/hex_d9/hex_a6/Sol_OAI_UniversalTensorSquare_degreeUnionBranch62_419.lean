-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_419
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T09:57:13.217454+00:00
-- url     : https://prove2.me/submissions/a3d8ab4b-d2d6-4b50-89c0-7a155de61d7e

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

lemma degreeUnionBranch62_419_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 24 8 degreeUnionState62_419 [8,8,8,14] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_419_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_419_oai
