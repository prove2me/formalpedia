-- Prove2me | Theorems.hex_17.hex_7b.Thm_O3_belowLaterCoefficient_le_beta
-- name    : O3.belowLaterCoefficient_le_beta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:50:20.511385+00:00
-- url     : https://prove2.me/theorems/177b93b3-a767-4749-ba14-2ff50693dc3f
-- title:
--   O3: below Later Coefficient le beta
-- statement:
--   Hence the later potential coefficient is nonpositive against
--   `beta_k = 1 + lambda * sigma * A_k`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L99-L106
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L99-L106

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
set_option autoImplicit true
open O3

theorem O3.belowLaterCoefficient_le_beta {M lambda sigma : ℝ}
    (hM : 0 < M) (hlambda : 0 < lambda) (hsigma : 0 < sigma)
    {k : ℕ} (hk : 1 ≤ k) :
    M * (belowWeightIncrement M (belowTau M lambda sigma) k) ^ 2 /
        belowWeight M (belowTau M lambda sigma) (k + 1) ≤
      1 + lambda * sigma * belowWeight M (belowTau M lambda sigma) k := by sorry
