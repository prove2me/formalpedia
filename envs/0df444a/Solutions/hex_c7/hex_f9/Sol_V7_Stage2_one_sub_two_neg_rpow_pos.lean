-- Prove2me | solution 1 for V7.Stage2.one_sub_two_neg_rpow_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:49:08.438873+00:00
-- url     : https://prove2.me/submissions/b47e803d-4865-46e5-96fb-c29dadce6361

import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Definitions.hex_a6.hex_54.Def_V7_Proofs_Stage2_Geometric
import Theorems.hex_d8.hex_0a.Thm_V7_Stage2_two_rpow_gt_one

set_option autoImplicit true
open V7
open V7.Stage2
open scoped BigOperators
namespace V7.Stage2
theorem _root_.solution {a : ℝ} (ha : 0 < a) :
    0 < 1 - (2 : ℝ) ^ (-a) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := two_rpow_gt_one ha
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
end V7.Stage2
