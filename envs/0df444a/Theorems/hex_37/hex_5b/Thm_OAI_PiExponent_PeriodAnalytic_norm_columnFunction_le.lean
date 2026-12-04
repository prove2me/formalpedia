-- Prove2me | Theorems.hex_37.hex_5b.Thm_OAI_PiExponent_PeriodAnalytic_norm_columnFunction_le
-- name    : OAI.PiExponent.PeriodAnalytic.norm_columnFunction_le
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:57:19.116427+00:00
-- url     : https://prove2.me/theorems/375bbc37-ab25-5a40-ab9f-5ed901ff57a8
-- title:
--   A disk bound for an interpolation column
-- statement:
--   The weighted height constraint on a column bounds its analytic function on the entire disk. The estimate is exponential in the height, with an explicit dependence on the radius.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Analysis/PeriodAnalytic.lean#L148-L170

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

open scoped BigOperators
open PiExponent.AnalyticCollision PiExponent.LogTailAnalytic

namespace PiExponent.PeriodAnalytic

theorem norm_columnFunction_le {m : ℕ} (h : ℕ) (a : Fin m → ℕ)
    (A : Fin m →₀ ℕ) (w : Fin m → ℝ) {R H w0 wstar : ℝ}
    (hR : 1 ≤ R) (hH : 0 ≤ H) (hw0 : 0 < w0) (hws : 0 < wstar)
    (hw : ∀ i, wstar ≤ w i) (hcol : w0 * h + ∑ i, w i * a i ≤ H)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖columnFunction h a A z‖ ≤
      Real.exp (H * (R / w0 + Real.log (2 * R) / wstar)) := by sorry

end PiExponent.PeriodAnalytic

end OAI
