-- Prove2me | solution 1 for ThreeSum.LightColorParametersCosts.wordBudget_powerBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:01:50.813214+00:00
-- url     : https://prove2.me/submissions/4ea01728-57be-40b2-8f85-ae5a2cdfd258

import Definitions.hex_2f.hex_9b.Def_Submission_ThreeSum_LightColorParameters
import Definitions.hex_52.hex_26.Def_Submission_ThreeSum_SharedReportingCostBounds
import Definitions.hex_4e.hex_58.Def_Submission_ThreeSum_LightColorParametersCosts
import Theorems.hex_c0.hex_ac.Thm_ThreeSum_LightColorParametersCosts_width_powerBound
import Theorems.hex_72.hex_64.Thm_ThreeSum_LightColorParametersCosts_count_powerBound
import Theorems.hex_8c.hex_17.Thm_ThreeSum_SharedReportingCosts_width_powerBound
import Definitions.hex_84.hex_53.Def_WeightedCache3SUM_Alias_851b6603dbe122fe
import Theorems.hex_1a.hex_5f.Thm_ThreeSum_StageBounds_PowerBound_const


set_option autoImplicit false
open ThreeSum ThreeSum.LightColorParametersCosts
open ColorParameters Scales StageBounds
open Filter Real
open scoped Topology
noncomputable section
namespace ThreeSum.LightColorParametersCosts
theorem _root_.solution : PowerBound wordBudget 0 :=
  (count_powerBound.add_same width_powerBound).add_same (PowerBound.const 10)
end ThreeSum.LightColorParametersCosts
