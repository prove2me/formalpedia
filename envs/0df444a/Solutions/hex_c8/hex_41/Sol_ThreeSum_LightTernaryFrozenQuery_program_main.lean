-- Prove2me | solution 1 for ThreeSum.LightTernaryFrozenQuery.program_main
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:54:51.381468+00:00
-- url     : https://prove2.me/submissions/e88fbd4e-6422-4b8e-831a-2106cf813ac7

import Definitions.hex_3a.hex_b7.Def_Submission_ThreeSum_LightTernaryQueryLookup
import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_80.hex_25.Def_Submission_ThreeSum_LightTernaryFrozenQuery

set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryFrozenQuery
open Light
namespace ThreeSum.LightTernaryFrozenQuery
theorem _root_.solution : program[0]? = some (body 0 1 3 4 5) := rfl
end ThreeSum.LightTernaryFrozenQuery
