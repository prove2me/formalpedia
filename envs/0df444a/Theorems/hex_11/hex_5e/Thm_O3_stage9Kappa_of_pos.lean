-- Prove2me | Theorems.hex_11.hex_5e.Thm_O3_stage9Kappa_of_pos
-- name    : O3.stage9Kappa_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:24.4256+00:00
-- url     : https://prove2.me/theorems/115e20d0-7702-4080-8a82-5163b74fa6a2
-- title:
--   O3: stage9 Kappa of pos
-- statement:
--   The O3 construction uses the stage9 Kappa of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L130-L133
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L130-L133

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3

theorem O3.stage9Kappa_of_pos {n i : ℕ} (hi : 0 < i) :
    stage9Kappa n i =
      (stage9Theta n 0) ^ 2 / (2 * (stage9Theta n i) ^ 2) := by sorry
