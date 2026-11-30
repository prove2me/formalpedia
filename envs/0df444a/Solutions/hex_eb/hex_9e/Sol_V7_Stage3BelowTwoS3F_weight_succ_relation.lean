-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.weight_succ_relation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:10:14.040828+00:00
-- url     : https://prove2.me/submissions/1e31b62f-a4b0-492d-91fa-f6297df542f0

import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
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
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    weight n (k + 1) = weight n k + increment n (k + 1) := by
  by_cases hs : k + 1 < n
  · rw [increment_of_lt hs]
    simp only [show k + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
    ring
  · have heq : k + 1 = n := by omega
    rw [heq, increment_at]
    have hweights : weight n n = weight n k := by
      rw [weight_at, weight_of_lt hk]
      have hcast : ((k : ℝ) + 1) = (n : ℝ) := by exact_mod_cast heq
      rw [hcast]
    rw [hweights]
    ring
end V7.Stage3BelowTwoS3F
