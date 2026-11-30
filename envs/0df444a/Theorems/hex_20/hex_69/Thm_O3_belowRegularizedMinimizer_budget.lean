-- Prove2me | Theorems.hex_20.hex_69.Thm_O3_belowRegularizedMinimizer_budget
-- name    : O3.belowRegularizedMinimizer_budget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:50:46.913273+00:00
-- url     : https://prove2.me/theorems/2069b9b9-01b1-4449-b5fb-47168e60ecd8
-- title:
--   O3: below Regularized Minimizer budget
-- statement:
--   Combined version of the source radius argument and regularizer budget,
--   still using the actual regularized minimizer property rather than a supplied
--   radius certificate.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L188-L199
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L188-L199

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
set_option autoImplicit true
open O3

theorem O3.belowRegularizedMinimizer_budget {d : ℕ} {p lambda sigma D : ℝ}
    (hlambda : 0 < lambda) (hsigma : 0 < sigma)
    {f : Point d → ℝ} {x0 xlambda : Point d}
    (hmin_nonempty : (MinimizerSet f).Nonempty)
    (hxlambda : ∀ z, belowPhi p lambda f x0 xlambda ≤
      belowPhi p lambda f x0 z)
    (hDR : minimizerDistance p f x0 ≤ D) :
    (1 / sigma) * quadraticRegularizer p x0 xlambda ≤
      D ^ 2 / (2 * sigma) := by sorry
