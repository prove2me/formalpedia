-- Prove2me | Theorems.hex_00.hex_30.Thm_OAI_PiExponent_polynomialOfCoefficients_coeff
-- name    : OAI.PiExponent.polynomialOfCoefficients_coeff
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:26.673809+00:00
-- url     : https://prove2.me/theorems/0030cccb-b1bf-5c77-bf73-643155647535
-- title:
--   Coefficients of the polynomial reconstructed from labels
-- statement:
--   The coefficient at the exponent associated with a selected label equals the value prescribed at that label.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Polynomials/AuxiliaryPolynomial.lean#L29-L45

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
open Filter Topology

namespace PiExponent

@[simp] theorem polynomialOfCoefficients_coeff {d : ℕ} (S : Finset (Fin d → ℕ))
    (x : S → ℂ) (a : S) :
    (polynomialOfCoefficients S x).coeff (InterpolationMatrix.exponentVector a.val) = x a := by sorry

end PiExponent

end OAI
