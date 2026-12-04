-- Prove2me | Theorems.hex_2c.hex_e0.Thm_OAI_PiExponent_JetGeometry_ideal_pow_le_rationalWeightedIdeal
-- name    : OAI.PiExponent.JetGeometry.ideal_pow_le_rationalWeightedIdeal
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:56:59.552483+00:00
-- url     : https://prove2.me/theorems/2ce087c8-573f-5377-8e15-1b3aa0646cc4
-- title:
--   Powers of an ideal with a weighted order bound
-- statement:
--   If every series in an ideal has weighted order at least H, then every series in its nth power has weighted order at least nH.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Jets/JetGeometry.lean#L183-L198

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

namespace PiExponent.JetGeometry

noncomputable section

open MvPowerSeries

variable {σ R : Type*} [CommRing R]

theorem ideal_pow_le_rationalWeightedIdeal (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (I : Ideal (MvPowerSeries σ R)) (H : ℚ)
    (hI : I ≤ rationalWeightedIdeal v hv H) (n : ℕ) :
    I ^ n ≤ rationalWeightedIdeal v hv (n * H) := by sorry

end

end PiExponent.JetGeometry

end OAI
