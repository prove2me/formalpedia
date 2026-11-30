-- Prove2me | solution 2 for OAI.UniversalTensorSquare.degreeUnionBranch43_432
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-19T03:09:15.621349+00:00
-- url     : https://prove2.me/submissions/22b04c6e-302f-45ec-a85c-41287cb88733

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace UniversalTensorSquare

theorem _root_.solution : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 8 16 13 degreeUnionState43_432 [13,14] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end
