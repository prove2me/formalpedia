-- Prove2me | solution 1 for O3.euclideanA_quadratic_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:07.808716+00:00
-- url     : https://prove2.me/submissions/c3f2720a-2ddd-4fdd-8406-f1416648614d

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_ad.hex_a3.Thm_O3_euclideanWeight_ge_half_succ
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] O3.euclideanA_succ

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1) ^ 2 / 4 ≤ euclideanA m := by
  induction m, hm using Nat.le_induction with
  | base =>
      norm_num [euclideanA, euclideanWeight]
  | succ k hk ih =>
      rw [euclideanA_succ]
      have ha := euclideanWeight_ge_half_succ ih
      norm_num only [Nat.cast_add, Nat.cast_one]
      nlinarith
end O3
