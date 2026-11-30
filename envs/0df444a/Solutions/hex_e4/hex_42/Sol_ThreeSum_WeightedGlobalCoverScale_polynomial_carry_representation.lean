-- Prove2me | solution 1 for ThreeSum.WeightedGlobalCoverScale.polynomial_carry_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:41:52.466142+00:00
-- url     : https://prove2.me/submissions/35673764-1138-4a37-bea4-108d373d3fa6

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_ff.hex_e1.Def_Submission_Weighted_Global_TernaryCoverCapParameters
import Definitions.hex_1d.hex_44.Def_Submission_ThreeSum_LocalCoverBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_02.hex_45.Def_Submission_Weighted_Global_TernaryCoverScale
import Theorems.hex_05.hex_e9.Thm_ThreeSum_WeightedGlobalCoverScale_fixed_representation_eventually
import Theorems.hex_92.hex_dc.Thm_ThreeSum_WeightedGlobalCoverScale_carry_factor_le

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalCoverScale
open TernaryJointType TernaryCoverLocal WeightedGlobalLocalParameters
open TernaryTypeLowerBound WeightedGlobalCoverCapParameters WeightedGlobalCoverFrequency
namespace ThreeSum.WeightedGlobalCoverScale
theorem _root_.solution (c d b : ℕ)
    (hb : b ≤ c*(fixedLength (scale 40000000000 c d)+1)^d) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((b*(family (scale 40000000000 c d) (momentOrder 40000000000)).length*
        rawThreshold (prime (scale 40000000000 c d))
          (sourceCap (scale 40000000000 c d) (prime (scale 40000000000 c d)))
          (momentOrder 40000000000))^
          (radixLength (scale 40000000000 c d) n) : ℝ) ≤
        (n : ℝ)^(1/10000000000 : ℝ) := by
  filter_upwards [fixed_representation_eventually c d] with n hn
  have h := Nat.pow_le_pow_left (carry_factor_le 40000000000 c d b hb)
    (radixLength (scale 40000000000 c d) n)
  exact (by exact_mod_cast h : _ ≤ ((localFactor 40000000000 c d)^
    (radixLength (scale 40000000000 c d) n) : ℝ)).trans hn
end ThreeSum.WeightedGlobalCoverScale
