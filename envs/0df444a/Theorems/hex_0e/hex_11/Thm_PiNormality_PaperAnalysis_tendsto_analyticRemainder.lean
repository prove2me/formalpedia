-- Prove2me | Theorems.hex_0e.hex_11.Thm_PiNormality_PaperAnalysis_tendsto_analyticRemainder
-- name    : PiNormality.PaperAnalysis.tendsto_analyticRemainder
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:01:08.02381+00:00
-- url     : https://prove2.me/theorems/0e11b4a1-91fd-50e2-8f55-806cb84c66b9
-- title:
--   Decay of the analytic remainder
-- statement:
--   For fixed admissible analytic data, the remainder in the interpolation determinant estimate tends to zero as the height tends to infinity.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPaperAnalysis.lean#L397-L417

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_ba.hex_0c.Def_PiBaseB_ResearchPaperAnalysis

/-!
# Interpolation, simplex estimates, analytic estimate and parameters in the paper

The analytic proof adapts `OAI.PiExponent.LiteralAnalytic` from the openai/math
repository at commit 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache 2.0).
It applies to each finite tuple of approximations before any geometric or
arithmetic parameter selection.
-/

open scoped BigOperators Topology
open Filter OAI OAI.PiExponent
open PiNormality.RestrictedComparison (collisionConstant)

namespace PiNormality.PaperAnalysis

namespace AnalyticData

variable {nu : ℝ} (d : AnalyticData nu)

end AnalyticData

theorem tendsto_analyticRemainder {nu : ℝ} (d : AnalyticData nu) :
    Tendsto (analyticRemainder d) atTop (𝓝 0) := by sorry

end PiNormality.PaperAnalysis
