-- Prove2me | Theorems.hex_38.hex_c2.Thm_O3_belowBarycenter_sub
-- name    : O3.belowBarycenter_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:49:58.01027+00:00
-- url     : https://prove2.me/theorems/38c22884-bbd1-406a-bb93-42168100b254
-- title:
--   O3: below Barycenter sub
-- statement:
--   The exact vector identity used in the one-step potential estimate.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L114-L122
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L114-L122

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
set_option autoImplicit true
open O3

theorem O3.belowBarycenter_sub {d : ℕ} {A a : ℝ}
    (hAa : A + a ≠ 0) (x v vnext : Point d) :
    belowBarycenter A a x vnext - belowBarycenter A a x v =
      (a / (A + a)) • (vnext - v) := by sorry
