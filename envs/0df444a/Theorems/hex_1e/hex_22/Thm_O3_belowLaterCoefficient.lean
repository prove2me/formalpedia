-- Prove2me | Theorems.hex_1e.hex_22.Thm_O3_belowLaterCoefficient
-- name    : O3.belowLaterCoefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:29:44.053405+00:00
-- url     : https://prove2.me/theorems/1e225141-8bb0-542a-a341-9db96e940ae9
-- title:
--   O3: below Later Coefficient
-- statement:
--   Exact later-step coefficient cancellation from the source tau equation.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L69-L95
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L69-L95

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
set_option autoImplicit true
open O3

theorem O3.belowLaterCoefficient {M lambda sigma : ℝ}
    (hM : 0 < M) (hlambda : 0 < lambda) (hsigma : 0 < sigma)
    {k : ℕ} (hk : 1 ≤ k) :
    M * (belowWeightIncrement M (belowTau M lambda sigma) k) ^ 2 /
        belowWeight M (belowTau M lambda sigma) (k + 1) =
      lambda * sigma * belowWeight M (belowTau M lambda sigma) k := by sorry
