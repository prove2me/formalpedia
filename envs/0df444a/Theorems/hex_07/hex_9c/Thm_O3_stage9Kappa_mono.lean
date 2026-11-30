-- Prove2me | Theorems.hex_07.hex_9c.Thm_O3_stage9Kappa_mono
-- name    : O3.stage9Kappa_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:42:46.294118+00:00
-- url     : https://prove2.me/theorems/079c0cbd-1b90-4475-a579-6046738b6654
-- title:
--   O3: stage9 Kappa mono
-- statement:
--   Interval form of monotonicity, convenient for finite certificate sums.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L179-L184
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L179-L184

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3

theorem O3.stage9Kappa_mono {n i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    stage9Kappa n i ≤ stage9Kappa n j := by sorry
