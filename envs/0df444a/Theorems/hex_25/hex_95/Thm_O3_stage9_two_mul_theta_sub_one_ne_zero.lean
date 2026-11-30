-- Prove2me | Theorems.hex_25.hex_95.Thm_O3_stage9_two_mul_theta_sub_one_ne_zero
-- name    : O3.stage9_two_mul_theta_sub_one_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:09.630481+00:00
-- url     : https://prove2.me/theorems/2595f44d-b001-4cff-b217-70b7975a2a9a
-- title:
--   O3: stage9 two mul theta sub one ne zero
-- statement:
--   The O3 construction uses the stage9 two mul theta sub one ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L76-L78
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L76-L78

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3

theorem O3.stage9_two_mul_theta_sub_one_ne_zero (n i : ℕ) :
    2 * stage9Theta n i - 1 ≠ 0 := by sorry
