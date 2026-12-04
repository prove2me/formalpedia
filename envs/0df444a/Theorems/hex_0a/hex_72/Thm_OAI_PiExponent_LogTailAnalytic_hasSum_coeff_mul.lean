-- Prove2me | Theorems.hex_0a.hex_72.Thm_OAI_PiExponent_LogTailAnalytic_hasSum_coeff_mul
-- name    : OAI.PiExponent.LogTailAnalytic.hasSum_coeff_mul
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:56:59.512185+00:00
-- url     : https://prove2.me/theorems/0a72df1d-9e82-59dc-9902-08b0f3584014
-- title:
--   The Cauchy product of two convergent power-series evaluations
-- statement:
--   Under the stated summability hypotheses the coefficient series for the product, evaluated at the same point, sums to the product of the two values.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Analysis/LogTailAnalytic.lean#L147-L164

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

open scoped BigOperators

namespace PiExponent.LogTailAnalytic

 

theorem hasSum_coeff_mul {f g : PowerSeries ℂ} {x y z : ℂ}
    (hf : HasSum (fun n => PowerSeries.coeff n f * z ^ n) x)
    (hg : HasSum (fun n => PowerSeries.coeff n g * z ^ n) y) :
    HasSum (fun n => PowerSeries.coeff n (f * g) * z ^ n) (x * y) := by sorry

 

end PiExponent.LogTailAnalytic

end OAI
