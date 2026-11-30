-- Prove2me | solution 1 for V7.Stage4AboveTwo.growthConstant_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:28:03.768681+00:00
-- url     : https://prove2.me/submissions/6076909d-39c8-4534-868a-1f88937a2e0a

import Definitions.hex_a2.hex_90.Def_V7_Proofs_Stage4AboveTwo_Geometry
import Definitions.hex_bc.hex_ed.Def_V7_Proofs_Stage4AboveTwo_Constants
import Theorems.hex_9c.hex_83.Thm_V7_Stage4AboveTwo_budgetConstant_pos

set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution {p : ℝ} (hp : 2 < p) :
    0 < aboveGrowthConstant p := by
  unfold aboveGrowthConstant
  exact Real.rpow_pos_of_pos (mul_pos (by norm_num) (budgetConstant_pos hp)) _
end V7.Stage4AboveTwo
