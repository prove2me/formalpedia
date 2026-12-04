-- Prove2me | Theorems.hex_27.hex_a2.Thm_PiNormality_PaperAnalysis_actual_minor_analytic_bound
-- name    : PiNormality.PaperAnalysis.actual_minor_analytic_bound
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:01:17.43854+00:00
-- url     : https://prove2.me/theorems/27a2a585-24e4-5b08-b742-153113b527cd
-- title:
--   An analytic upper bound for a selected interpolation minor
-- statement:
--   For each nonzero selected minor, the normalized logarithm of its norm is bounded by the analytic error, a height-dependent remainder, and the larger of the collision and approximation contributions.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPaperAnalysis.lean#L376-L395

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

theorem actual_minor_analytic_bound {nu : ℝ} (d : AnalyticData nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (selection : Row d H → Column d H)
    (hne : (actualMinor d H selection).det ≠ 0) :
    Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H) ≤
      d.analyticError + analyticRemainder d H +
        max (-collisionRate d H)
          (-nu * ((d.A : ℝ) * (1 - d.eta) - actualMean d H)) := by sorry

end PiNormality.PaperAnalysis
