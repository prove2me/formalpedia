-- Prove2me | solution 1 for O3.stage9Theta_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:18.099788+00:00
-- url     : https://prove2.me/submissions/f639b917-25ce-413b-8f3c-27ce2cd53f70

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_f1.hex_60.Thm_O3_stage9Theta_of_pos
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_89.hex_d8.Thm_O3_ogmgThetaTail_pos
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_8e.hex_3c.Thm_O3_thetaStep_ge_add_half
import Theorems.hex_5d.hex_d7.Thm_O3_thetaZeroStep_ge_sqrtTwo_mul
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] O3.stage9Theta_zero

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {n i : ℕ} (hin : i < n) :
    stage9Theta n (i + 1) ≤ stage9Theta n i := by
  by_cases hi : i = 0
  · subst i
    rw [stage9Theta_zero, ogmgThetaZero,
      stage9Theta_of_pos (by omega : 0 < (0 + 1 : ℕ))]
    have hn : 1 ≤ n := by omega
    have hsqrt : 1 ≤ Real.sqrt 2 := by
      exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have htpos := ogmgThetaTail_pos (n - 1)
    have hz := thetaZeroStep_ge_sqrtTwo_mul htpos.le
    nlinarith
  · have hip : 0 < i := Nat.pos_of_ne_zero hi
    rw [stage9Theta_of_pos hip,
      stage9Theta_of_pos (by omega : 0 < i + 1)]
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    rw [hsub, ogmgThetaTail]
    have hstep := thetaStep_ge_add_half
      (le_of_lt (ogmgThetaTail_pos (n - (i + 1))))
    linarith
end O3
