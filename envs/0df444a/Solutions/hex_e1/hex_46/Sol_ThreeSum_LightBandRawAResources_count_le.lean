-- Prove2me | solution 1 for ThreeSum.LightBandRawAResources.count_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:43:07.913565+00:00
-- url     : https://prove2.me/submissions/5c8554dc-2866-4d6c-b210-dbf00e28848b

import Definitions.hex_79.hex_b6.Def_Submission_ThreeSum_EncodedColorLayout
import Definitions.hex_6e.hex_62.Def_Submission_ThreeSum_LightBandRawAResources
import Theorems.hex_d2.hex_77.Thm_ThreeSum_BandPartition_size_le
import Theorems.hex_1a.hex_7e.Thm_ThreeSum_LightPrimePool_size_le


set_option autoImplicit false
open ThreeSum ThreeSum.LightBandRawAResources
open Light EncodedColorLayout
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
namespace ThreeSum.LightBandRawAResources
theorem _root_.solution (n g : ℕ) : ColorBandBounds.count n g ≤ 3*n^2 :=
  Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (BandPartition.size_le n g) 2)
end ThreeSum.LightBandRawAResources
