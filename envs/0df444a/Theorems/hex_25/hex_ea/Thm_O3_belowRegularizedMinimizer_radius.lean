-- Prove2me | Theorems.hex_25.hex_ea.Thm_O3_belowRegularizedMinimizer_radius
-- name    : O3.belowRegularizedMinimizer_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:30:09.653097+00:00
-- url     : https://prove2.me/theorems/25ea5f72-784a-4ba7-8855-ea107fe10b1e
-- title:
--   O3: below Regularized Minimizer radius
-- statement:
--   A genuine minimizer of the regularized objective lies no farther from the
--   center than the `sInf` distance to the original minimizer set.  This avoids
--   assuming that the `sInf` itself is attained.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L132-L154
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L132-L154

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
set_option autoImplicit true
open O3

theorem O3.belowRegularizedMinimizer_radius {d : ℕ} {p lambda : ℝ}
    (hlambda : 0 < lambda)
    {f : Point d → ℝ} {x0 xlambda : Point d}
    (hmin_nonempty : (MinimizerSet f).Nonempty)
    (hxlambda : ∀ z, belowPhi p lambda f x0 xlambda ≤
      belowPhi p lambda f x0 z) :
    lpNorm p (xlambda - x0) ≤ minimizerDistance p f x0 := by sorry
