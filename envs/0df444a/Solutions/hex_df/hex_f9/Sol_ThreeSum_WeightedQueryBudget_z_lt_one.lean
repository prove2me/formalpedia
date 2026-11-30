-- Prove2me | solution 1 for ThreeSum.WeightedQueryBudget.z_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:45:32.387198+00:00
-- url     : https://prove2.me/submissions/64710d3e-6b2f-4bb2-bfc5-f5382f2605bb

import Definitions.hex_f7.hex_f3.Def_Submission_Weighted_PreparedWanted
import Definitions.hex_db.hex_7b.Def_Submission_Weighted_Schedule
import Definitions.hex_5e.hex_37.Def_Submission_Weighted_Parameters
import Definitions.hex_fa.hex_a6.Def_Submission_Weighted_QueryBudget

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedQueryBudget
open Real TernaryJointType WeightedSchedule WeightedCacheParameters
open WeightedBankEnumeration (cacheCost)
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace ThreeSum.WeightedQueryBudget
theorem _root_.solution : zRoot<1 := by norm_num [zRoot]
end ThreeSum.WeightedQueryBudget
