-- Prove2me | Theorems.hex_42.hex_3e.Thm_HodgeComputer_PolarizedK3Remainder_normalDerivative_relPrime
-- name    : HodgeComputer.PolarizedK3Remainder.normalDerivative_relPrime
-- status  : Proved
-- author  : @shivm
-- created : 2026-11-07T03:44:05.754167+00:00
-- url     : https://prove2.me/theorems/423e5c24-c1e0-491e-a4eb-40bad3d7c844
-- title:
--   Polarized k3 remainder: the first normal derivative is a legal denominator
-- statement:
--   For exactly the sextic $F$ of the polarized-k3-remainder instance, its first partial derivative is relatively prime to $F$:
--
--   $$\operatorname{IsRelPrime}_{\mathbb C[X_0,X_1,X_2,Y_0,Y_1,Y_2]}\left(F,\frac{\partial F}{\partial X_0}\right).$$
--
--   Every common polynomial divisor is therefore a unit. This is the denominator-admissibility condition for the normal-chart certificate construction. The assertion concerns polynomial relative primality, not comaximality.
-- source:
--   https://github.com/hodge-computer/sextics/blob/83fbf5c9a0afe9136ce4f1ed324d085a2c899bd0/data/polarized-k3-remainder/instance.rec; derived exact coprimality consequence, proved by line specialization.

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart

set_option autoImplicit false
open HodgeComputer HodgeComputer.PolarizedK3Remainder

theorem HodgeComputer.PolarizedK3Remainder.normalDerivative_relPrime :
    IsRelPrime F (NormalChart.normal F) := by sorry
