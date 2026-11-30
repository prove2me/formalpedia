-- Prove2me | solution 1 for ThreeSum.LightTernaryBankSweep.time_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:08:18.782247+00:00
-- url     : https://prove2.me/submissions/ba8066ac-bca3-48b0-94cb-951fa8f17772

import Definitions.hex_44.hex_21.Def_Submission_ThreeSum_LightTernaryBankAssembly
import Definitions.hex_fd.hex_d8.Def_Submission_ThreeSum_LightTernaryBankResources
import Theorems.hex_a7.hex_96.Thm_ThreeSum_LightTernaryBankCoordinate_time_bound
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_53.hex_e2.Thm_ThreeSum_LightTernaryInversePass_time_bound
import Theorems.hex_2e.hex_b6.Thm_ThreeSum_LightTernaryLookup_time_bound
import Theorems.hex_92.hex_3a.Thm_ThreeSum_LightTernaryMetadata_time_bound
import Theorems.hex_2a.hex_e2.Thm_ThreeSum_LightTernaryPass_time_bound


set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryBankSweep
namespace ThreeSum.LightTernaryBankSweep
theorem _root_.solution (N L n : ℕ) : time N L n≤4000*(N+1)*(N+L+1)*(n+1) := by
  have hc := LightTernaryBankCoordinate.time_bound N L n
  have hm := Nat.mul_le_mul_left N hc
  unfold time
  nlinarith only [hm]
end ThreeSum.LightTernaryBankSweep
