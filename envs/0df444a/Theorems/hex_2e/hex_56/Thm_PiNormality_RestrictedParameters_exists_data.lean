-- Prove2me | Theorems.hex_2e.hex_56.Thm_PiNormality_RestrictedParameters_exists_data
-- name    : PiNormality.RestrictedParameters.exists_data
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:03:02.839357+00:00
-- url     : https://prove2.me/theorems/2e56a00e-e6b4-5f48-89f1-bf9a10885f29
-- title:
--   Selecting admissible data from fixed-base approximants
-- statement:
--   If arbitrarily large powers of the base admit approximations of the prescribed accuracy, then under the given parameter hypotheses one can select a data set satisfying the separation, size and approximation requirements.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchRestrictedParameters.lean#L236-L351

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_4e.hex_d2.Def_PiBaseB_Approximation_Parameters

/-! Extracted parameter lemmas for approximations with power denominators.
The selection and geometric fields follow the upstream PiExponent construction. -/

open Filter
open scoped Topology
open OAI OAI.PiExponent

namespace PiNormality.RestrictedParameters

theorem exists_data
    (b : ℕ) (nu Lambda c : ℝ) (hnu : 1 < nu) (hLambda : 0 < Lambda) (hc : 0 < c)
    (hbad : ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu) ∧ ∃ e : ℕ, q = b ^ e) :
    Nonempty (Data b nu Lambda c) := by sorry

namespace Data

variable {b : ℕ} {nu Lambda c : ℝ} (d : Data b nu Lambda c)

end Data

end PiNormality.RestrictedParameters
