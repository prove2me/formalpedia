-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedNearEnumeration.time_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T10:17:06.184636+00:00
-- url     : https://prove2.me/submissions/0080ea1d-cce0-4814-9b4a-21fa0a9f6095

import Definitions.hex_08.hex_4f.Def_Submission_ThreeSum_LightTernaryEnumeration
import Definitions.hex_68.hex_13.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_NearEnumeration
import Definitions.hex_95.hex_aa.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_LightNearEnumeration
import Theorems.hex_0a.hex_ce.Thm_ThreeSum_TernaryEnumeration_visits_le
import Theorems.hex_0c.hex_d9.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_visits_le
import Theorems.hex_ba.hex_4a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearEnumeration_visits_le


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedNearEnumeration
open Light ThreeSum.LightSubsetAddress ThreeSum.WeightedAddresses
open ThreeSum.WeightedEnumeration (digitCost)
open ThreeSum.WeightedNearEnumeration
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {lim : Limits} {P : Program}
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedNearEnumeration
theorem _root_.solution (qs : List ℕ) (D : ℕ) :
    time qs D ≤ 900*((qs.length+1)*(words qs D).length) :=
  Nat.mul_le_mul_left 900 (visits_le qs D)
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedNearEnumeration
