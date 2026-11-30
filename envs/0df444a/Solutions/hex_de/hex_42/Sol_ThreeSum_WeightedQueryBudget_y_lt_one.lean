-- Prove2me | solution 1 for ThreeSum.WeightedQueryBudget.y_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:51:30.753938+00:00
-- url     : https://prove2.me/submissions/3deafc57-32a1-4967-bd69-e47448811411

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
theorem _root_.solution : yRoot<1 := by norm_num [yRoot]
end ThreeSum.WeightedQueryBudget
