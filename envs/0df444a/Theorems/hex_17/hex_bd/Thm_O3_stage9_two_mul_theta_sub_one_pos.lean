-- Prove2me | Theorems.hex_17.hex_bd.Thm_O3_stage9_two_mul_theta_sub_one_pos
-- name    : O3.stage9_two_mul_theta_sub_one_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:41.748991+00:00
-- url     : https://prove2.me/theorems/17bda48d-e14a-4320-821c-3056da6ecf02
-- title:
--   O3: stage9 two mul theta sub one pos
-- statement:
--   The other source denominator `2 theta_i - 1` is strictly positive.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L60-L74
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L60-L74

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3

theorem O3.stage9_two_mul_theta_sub_one_pos (n i : ℕ) :
    0 < 2 * stage9Theta n i - 1 := by sorry
