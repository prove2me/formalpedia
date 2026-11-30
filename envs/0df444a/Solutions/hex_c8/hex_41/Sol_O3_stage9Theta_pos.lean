-- Prove2me | solution 1 for O3.stage9Theta_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:38.696422+00:00
-- url     : https://prove2.me/submissions/8af4bf71-b114-4441-b88c-7761adaf22e3

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_e8.hex_ef.Thm_O3_thetaZeroStep_pos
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
theorem _root_.solution (n i : ℕ) : 0 < stage9Theta n i := by
  by_cases hi : i = 0
  · subst i
    rw [stage9Theta_zero, ogmgThetaZero]
    exact thetaZeroStep_pos _
  · rw [stage9Theta, if_neg hi]
    exact ogmgThetaTail_pos _
end O3
