-- Prove2me | solution 1 for ThreeSum.LightLocalCoverResources.envelope_le_search
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:22:32.542178+00:00
-- url     : https://prove2.me/submissions/ac209227-6f20-44d6-a34f-418c9bad2eff

import Definitions.hex_8e.hex_d1.Def_Submission_ThreeSum_LightLocalCoverSetup
import Definitions.hex_67.hex_f8.Def_Submission_ThreeSum_LightLocalCoverCost
import Definitions.hex_c7.hex_1e.Def_Submission_ThreeSum_LightLocalCoverMagnitude
import Definitions.hex_5d.hex_6f.Def_Submission_ThreeSum_LightLocalCoverResources
import Theorems.hex_50.hex_be.Thm_ThreeSum_Scales_muZero_eq_twice_half


set_option autoImplicit false
open ThreeSum ThreeSum.LightLocalCoverResources
open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverTables
open LightLocalCoverLayout LightLocalCoverMagnitude
set_option maxHeartbeats 1800000
namespace ThreeSum.LightLocalCoverResources
theorem _root_.solution {n : ℕ} (hh : 1 ≤ Scales.microHalf (Scales.inputBits n)) :
    envelope (Scales.microHalf (Scales.inputBits n)) ≤ Scales.localSearch 4000000 n := by
  unfold envelope Scales.localSearch
  rw [Scales.muZero_eq_twice_half]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  omega
end ThreeSum.LightLocalCoverResources
