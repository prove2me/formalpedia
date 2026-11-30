-- Prove2me | solution 1 for ThreeSum.LightQueryBox.time_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:11:06.909572+00:00
-- url     : https://prove2.me/submissions/7c52d821-92aa-4ff3-afcc-4807e95cf9eb

import Definitions.hex_4d.hex_b4.Def_Submission_ThreeSum_LightStageLookup
import Definitions.hex_14.hex_df.Def_Submission_ThreeSum_LightMaskMinimum
import Definitions.hex_78.hex_c5.Def_Submission_ThreeSum_MaskDifference
import Definitions.hex_f9.hex_23.Def_Submission_ThreeSum_LightQueryBox
import Definitions.hex_78.hex_36.Def_WeightedCache3SUM_Alias_395153661a990775
import Theorems.hex_2a.hex_16.Thm_ThreeSum_LightDownsetAddress_time_bound
import Theorems.hex_4a.hex_19.Thm_ThreeSum_LightDownsetSize_time_bound
import Theorems.hex_2d.hex_d5.Thm_ThreeSum_LightMaskMinimum_time_bound
import Theorems.hex_64.hex_5b.Thm_ThreeSum_LightStageLookup_time_bound
import Theorems.hex_12.hex_46.Thm_ThreeSum_LightSubsetEnumerationSetup_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_aa.hex_56.Thm_ThreeSum_LightSubsetSetup_time_bound
import Theorems.hex_7e.hex_b4.Thm_ThreeSum_LightZetaBatch_time_bound
import Theorems.hex_7a.hex_d1.Thm_ThreeSum_LightZetaCell_time_bound
import Definitions.hex_9d.hex_6e.Def_WeightedCache3SUM_Alias_223d9caf4e7f660b
import Definitions.hex_2f.hex_5f.Def_WeightedCache3SUM_Alias_c2a1891cab57c5b2


set_option autoImplicit false
open ThreeSum ThreeSum.LightQueryBox
open Light ThreeSum.SubsetAddress ThreeSum.MaskDifference
open ThreeSum.LightPascal ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightQueryBox
theorem _root_.solution (L : ℕ) : time L ≤ 3500*(L+1)^2 := by
  have hm := LightMaskMinimum.time_bound L
  have hl := LightStageLookup.time_bound L
  have hp : 1 ≤ (L+1)^2 := Nat.one_le_pow' 2 L
  unfold time
  omega
end ThreeSum.LightQueryBox
