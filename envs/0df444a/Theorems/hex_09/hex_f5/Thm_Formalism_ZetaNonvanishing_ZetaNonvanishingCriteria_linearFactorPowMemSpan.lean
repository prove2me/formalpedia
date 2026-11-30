-- Prove2me | Theorems.hex_09.hex_f5.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_linearFactorPowMemSpan
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.linearFactorPowMemSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:45:55.067117+00:00
-- url     : https://prove2.me/theorems/09f57af9-0dfa-5617-8978-3ffb9d259932
-- title:
--   Zeta Nonvanishing Criteria: linear Factor Pow Mem Span
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the linear Factor Pow Mem Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L159-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L159-L177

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

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.linearFactorPowMemSpan : FirstRelationTorsion := by sorry
