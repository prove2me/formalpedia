-- Prove2me | Theorems.hex_1a.hex_7e.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_mul_succ_le_of_sq_mul_le
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.mul_succ_le_of_sq_mul_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:47:52.609947+00:00
-- url     : https://prove2.me/theorems/1a7ec3e4-4bfe-49a7-a4c2-389ac1addc49
-- title:
--   Zeta Nonvanishing Criteria: mul succ le of sq mul le
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the mul succ le of sq mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L107-L112

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_eb.hex_81.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_DistinguishedPowMemSpanOfTrichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.mul_succ_le_of_sq_mul_le (m r s b e : ℕ) (hm : 2 ≤ m) (hb : b < s * m ^ 2)
    (he : (m + 1) ^ 2 * r ≤ (m + 1) * e + b) : r * (m + 1) ≤ (s + e) * m := by sorry
