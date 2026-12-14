-- Prove2me | solution 2 for ThreeSum.SharedReportingBankLevels.baseAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:50.675376+00:00
-- url     : https://prove2.me/submissions/a39066b7-bb6e-401c-a490-74385e5fb807

import Mathlib
import Definitions.hex_37.hex_eb.Def_Submission_ThreeSum_SharedReportingBankMemory
import Definitions.hex_27.hex_a2.Def_Submission_ThreeSum_LightSwitchDepth
import Definitions.hex_4e.hex_5d.Def_Submission_ThreeSum_SharedReportingBankLevels
set_option autoImplicit false
open ThreeSum ThreeSum.SharedReportingBankLevels
open Light SubsetAddress LightReportingPrefixCatalog LightReportingSuffixCatalog
open SharedReportingBankLayout SharedReportingBankData
set_option maxHeartbeats 120000
theorem solution (base h J : ℕ) : baseAt base h J 0=base := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
