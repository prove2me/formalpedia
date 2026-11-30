-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.weight_sub_increment_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:10:11.200911+00:00
-- url     : https://prove2.me/submissions/913d9700-54c2-4499-990d-8b035f1588b0

import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_d3.hex_38.Thm_V7_Stage3BelowTwoS3F_increment_formula
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution {n k : ℕ} (hk : k < n) :
    weight n k - (increment n k) ^ (2 : ℕ) = ((4 : ℝ) * k + 3) / 16 := by
  rw [weight_of_lt hk, increment_formula hk]
  push_cast
  ring
end V7.Stage3BelowTwoS3F
