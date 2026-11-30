-- Prove2me | Theorems.hex_08.hex_25.Thm_O3_belowFirstCoefficient
-- name    : O3.belowFirstCoefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:29:51.832488+00:00
-- url     : https://prove2.me/theorems/08258b14-169c-4e05-8ca7-92d2290f7892
-- title:
--   O3: below First Coefficient
-- statement:
--   The first-step coefficient is exactly one.  This theorem deliberately
--   does not route through the later stationary recurrence.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L54-L57
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L54-L57

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
set_option autoImplicit true
open O3

theorem O3.belowFirstCoefficient {M tau : ℝ} (hM : M ≠ 0) :
    M * (belowWeightIncrement M tau 0) ^ 2 / belowWeight M tau 1 = 1 := by sorry
