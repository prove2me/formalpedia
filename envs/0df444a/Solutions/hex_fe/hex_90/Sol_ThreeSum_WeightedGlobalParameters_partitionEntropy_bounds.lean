-- Prove2me | solution 1 for ThreeSum.WeightedGlobalParameters.partitionEntropy_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:08:48.883625+00:00
-- url     : https://prove2.me/submissions/138d9af8-2db1-4333-bc36-0539b766eb53

import Definitions.hex_5e.hex_37.Def_Submission_Weighted_Parameters
import Definitions.hex_cb.hex_a3.Def_Submission_ThreeSum_BinomialEntropy
import Definitions.hex_5a.hex_c6.Def_Submission_Weighted_GlobalParameters
import Theorems.hex_93.hex_68.Thm_ThreeSum_WeightedGlobalParameters_log_two_pos
import Theorems.hex_a0.hex_e1.Thm_ThreeSum_WeightedGlobalParameters_log_two_bounds
import Theorems.hex_25.hex_3b.Thm_ThreeSum_Parameters_log_two_pos
import Theorems.hex_0f.hex_fc.Thm_WeightedCacheParameters_Gn_bounds


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace ThreeSum.WeightedGlobalParameters
theorem _root_.solution : (20506/100000 : ℝ)≤partitionEntropy ∧ partitionEntropy≤(20507/100000 : ℝ) := by
  have hx := WeightedCacheParameters.Gn_bounds
  have hl := log_two_bounds
  constructor
  · apply (le_div_iff₀ log_two_pos).mpr
    linarith [hx.1,hl.2]
  · apply (div_le_iff₀ log_two_pos).mpr
    linarith [hx.2,hl.1]
end ThreeSum.WeightedGlobalParameters
