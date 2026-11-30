-- Prove2me | Theorems.hex_44.hex_9a.Thm_HodgeComputer_QuadraticCubicPullback_normalDerivative_relPrime
-- name    : HodgeComputer.QuadraticCubicPullback.normalDerivative_relPrime
-- status  : Proved
-- author  : @shivm
-- created : 2026-11-07T03:44:16.424184+00:00
-- url     : https://prove2.me/theorems/449a7db2-5b4c-4351-afd6-7e633bab4a97
-- title:
--   Quadratic cubic pullback: the first normal derivative is a legal denominator
-- statement:
--   For exactly the sextic $F$ of the quadratic-cubic-pullback instance, its first partial derivative is relatively prime to $F$:
--
--   $$\operatorname{IsRelPrime}_{\mathbb C[X_0,X_1,X_2,Y_0,Y_1,Y_2]}\left(F,\frac{\partial F}{\partial X_0}\right).$$
--
--   Every common polynomial divisor is therefore a unit. This is the denominator-admissibility condition for the normal-chart certificate construction. The assertion concerns polynomial relative primality, not comaximality.
-- source:
--   https://github.com/hodge-computer/sextics/blob/83fbf5c9a0afe9136ce4f1ed324d085a2c899bd0/data/quadratic-cubic-pullback/instance.rec; derived exact coprimality consequence, proved by line specialization.

import Definitions.hex_d7.hex_08.Def_HodgeComputerQuadraticCubicPullback
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart

set_option autoImplicit false
open HodgeComputer HodgeComputer.QuadraticCubicPullback

theorem HodgeComputer.QuadraticCubicPullback.normalDerivative_relPrime :
    IsRelPrime F (NormalChart.normal F) := by sorry
