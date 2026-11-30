-- Prove2me | Theorems.hex_0e.hex_c1.Thm_O3_belowRegularizer_le_radius_budget
-- name    : O3.belowRegularizer_le_radius_budget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:30:02.292232+00:00
-- url     : https://prove2.me/theorems/0ec1db02-7f58-5e3d-ae43-ab850377534d
-- title:
--   O3: below Regularizer le radius budget
-- statement:
--   Radius comparison gives the exact regularizer budget appearing in the
--   final source gap bound.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L172-L183
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L172-L183

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
set_option autoImplicit true
open O3

theorem O3.belowRegularizer_le_radius_budget {d : ℕ} {p sigma D R : ℝ}
    (hsigma : 0 < sigma) (hR : 0 ≤ R) (hDR : R ≤ D)
    {x0 x : Point d} (hxR : lpNorm p (x - x0) ≤ R) :
    (1 / sigma) * quadraticRegularizer p x0 x ≤ D ^ 2 / (2 * sigma) := by sorry
