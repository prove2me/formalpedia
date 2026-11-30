-- Prove2me | Theorems.hex_2e.hex_6c.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_abs_kernelHessianCoord_first_apply_le
-- name    : V7.Stage5AboveTwoLower.S5AHessianContinuity.abs_kernelHessianCoord_first_apply_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:48:17.440556+00:00
-- url     : https://prove2.me/theorems/2e6c04ed-e54d-4fb5-9aa5-416946ffb7ab
-- title:
--   S5 AHessian Continuity: abs kernel Hessian Coord first apply le
-- statement:
--   The S5 AHessian Continuity construction uses the abs kernel Hessian Coord first apply le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AHessianContinuity/HessianContinuity.lean#L70-L118
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AHessianContinuity/HessianContinuity.lean#L70-L118

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair

theorem V7.Stage5AboveTwoLower.S5AHessianContinuity.abs_kernelHessianCoord_first_apply_le {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) {d : ℕ}
    (x h : Point d) (hx : x ≠ 0) (i : Fin d) :
    |((4 * theta * O3.Experimental.scalarJ r (x i)) •
      ((2 * theta / r - 1) * O3.lpPower r x ^ (2 * theta / r - 2)) •
        lpPowerFDeriv r x) h| ≤
      (4 * theta * |2 * theta / r - 1| * r * lpAmbientConstant r d) *
        O3.lpNorm r x ^ (2 * theta - 2) * ‖h‖ := by sorry
