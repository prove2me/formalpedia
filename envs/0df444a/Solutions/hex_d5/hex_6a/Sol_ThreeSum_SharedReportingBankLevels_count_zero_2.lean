-- Prove2me | solution 2 for ThreeSum.SharedReportingBankLevels.count_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:43.193747+00:00
-- url     : https://prove2.me/submissions/cc298488-fd3d-4769-8ff0-9c946327d409

import Mathlib
import Definitions.hex_37.hex_eb.Def_Submission_ThreeSum_SharedReportingBankMemory
import Definitions.hex_27.hex_a2.Def_Submission_ThreeSum_LightSwitchDepth
import Definitions.hex_4e.hex_5d.Def_Submission_ThreeSum_SharedReportingBankLevels
set_option autoImplicit false
open ThreeSum ThreeSum.SharedReportingBankLevels
open Light SubsetAddress LightReportingPrefixCatalog LightReportingSuffixCatalog
open SharedReportingBankLayout SharedReportingBankData
set_option maxHeartbeats 120000
theorem solution (h : ℕ) : count h 0=1 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
