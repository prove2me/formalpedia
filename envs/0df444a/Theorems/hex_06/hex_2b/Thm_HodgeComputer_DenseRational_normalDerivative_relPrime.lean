-- Prove2me | Theorems.hex_06.hex_2b.Thm_HodgeComputer_DenseRational_normalDerivative_relPrime
-- name    : HodgeComputer.DenseRational.normalDerivative_relPrime
-- status  : Proved
-- author  : @shivm
-- created : 2026-11-07T03:44:36.050104+00:00
-- url     : https://prove2.me/theorems/062bff1a-7754-4e80-aada-c28b9edff595
-- title:
--   Dense rational: the first normal derivative is a legal denominator
-- statement:
--   For exactly the sextic $F$ of the dense-rational instance, its first partial derivative is relatively prime to $F$:
--
--   $$\operatorname{IsRelPrime}_{\mathbb C[X_0,X_1,X_2,Y_0,Y_1,Y_2]}\left(F,\frac{\partial F}{\partial X_0}\right).$$
--
--   Every common polynomial divisor is therefore a unit. This is the denominator-admissibility condition for the normal-chart certificate construction. The assertion concerns polynomial relative primality, not comaximality.
-- source:
--   https://github.com/hodge-computer/sextics/blob/83fbf5c9a0afe9136ce4f1ed324d085a2c899bd0/data/dense-rational/instance.rec; derived exact coprimality consequence, proved by line specialization.

import Definitions.hex_5d.hex_9f.Def_HodgeComputerDenseRational
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart

set_option autoImplicit false
open HodgeComputer HodgeComputer.DenseRational

theorem HodgeComputer.DenseRational.normalDerivative_relPrime :
    IsRelPrime F (NormalChart.normal F) := by sorry
