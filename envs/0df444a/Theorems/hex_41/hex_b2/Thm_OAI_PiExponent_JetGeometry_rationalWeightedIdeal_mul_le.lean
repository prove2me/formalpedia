-- Prove2me | Theorems.hex_41.hex_b2.Thm_OAI_PiExponent_JetGeometry_rationalWeightedIdeal_mul_le
-- name    : OAI.PiExponent.JetGeometry.rationalWeightedIdeal_mul_le
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:06.417693+00:00
-- url     : https://prove2.me/theorems/41b20f9c-ba08-567f-a4a1-b7cc3599d8b4
-- title:
--   Weighted orders add under multiplication of ideals
-- statement:
--   For nonnegative rational weights, the product of the power-series ideals at thresholds H and K lies in the ideal at threshold H+K.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Jets/JetGeometry.lean#L163-L181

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

theorem rationalWeightedIdeal_mul_le (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i) (H K : ℚ) :
    (rationalWeightedIdeal v hv H : Ideal (MvPowerSeries σ R)) *
      rationalWeightedIdeal v hv K ≤ rationalWeightedIdeal v hv (H + K) := by sorry

end

end PiExponent.JetGeometry

end OAI
