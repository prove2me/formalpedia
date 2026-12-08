-- Prove2me | solution 2 for ThreeSum.LightTernaryFrozenQuery.program_main
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:46:54.277845+00:00
-- url     : https://prove2.me/submissions/de1de9fe-26d2-42af-82b1-06e495a32fe1

import Definitions.hex_3a.hex_b7.Def_Submission_ThreeSum_LightTernaryQueryLookup
import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_80.hex_25.Def_Submission_ThreeSum_LightTernaryFrozenQuery
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryFrozenQuery
open Light
theorem solution : program[0]? = some (body 0 1 3 4 5) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
