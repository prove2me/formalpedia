-- Prove2me | Theorems.hex_1e.hex_f5.Thm_PiNormality_ClearedMinor_cheap_count_of_collision
-- name    : PiNormality.ClearedMinor.cheap_count_of_collision
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:43.03863+00:00
-- url     : https://prove2.me/theorems/1ef56172-3211-542c-88c9-b01912d9270f
-- title:
--   Counting low-cost labels under a collision-rate bound
-- statement:
--   The lower bound on the collision rate implies an upper bound of eta times the row count for the number of labels in the indicated low-cost range.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchCheapTags.lean#L7-L34

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

open OAI.PiExponent

namespace PiNormality.ClearedMinor

/-- The collision estimate already used on the analytic side forces the cheap-tag
count needed by the strengthened arithmetic side. -/
theorem cheap_count_of_collision {K M N : ℕ} {w H c η : ℝ}
    (hw : 0 < w) (hH : w ≤ H) (hK : 2 * K ≤ w)
    (hc1 : c ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hrate : 1 ≤ c * η ^ 2 * (M : ℝ) / (H * N)) :
    ((K * (⌊H / w⌋₊ + 1) * N : ℕ) : ℝ) ≤ η * M := by sorry

end PiNormality.ClearedMinor
