-- Prove2me | solution 1 for ThreeSum.LightWeightedPredecessor.code_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:59:41.272993+00:00
-- url     : https://prove2.me/submissions/7bd64331-9272-4ac7-a22a-2613242287f5

import Definitions.hex_a9.hex_84.Def_Submission_ThreeSum_LightTernaryRankTable
import Definitions.hex_f8.hex_29.Def_Submission_Weighted_LightCost
import Definitions.hex_2b.hex_5c.Def_Submission_ThreeSum_TernaryEuler
import Definitions.hex_25.hex_1a.Def_Submission_Weighted_Predecessor
import Definitions.hex_4b.hex_b2.Def_WeightedCache3SUM_Alias_88b09a412b2c33a9
import Theorems.hex_ed.hex_5e.Thm_ThreeSum_SubsetAddress_IsMask_high
import Theorems.hex_ec.hex_ec.Thm_ThreeSum_SubsetAddress_IsMask_low


set_option autoImplicit false
open ThreeSum ThreeSum.LightWeightedPredecessor
open Light ThreeSum.LightSubsetAddress ThreeSum.MaskErase
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryCodeSemantics
open ThreeSum.TernaryEuler
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace ThreeSum.LightWeightedPredecessor
theorem _root_.solution {N low high m : ℕ} (hm : m<2^(2*N)) :
    code N low high m<2^(2*N) := by
  unfold code LightTernaryCodes.zeroCode LightTernaryCodes.oneCode
  split_ifs
  · exact (eraseMask_le ((eraseMask_le hm).trans_lt hm)).trans_lt
      ((eraseMask_le hm).trans_lt hm)
  · exact (eraseMask_le hm).trans_lt hm
end ThreeSum.LightWeightedPredecessor
