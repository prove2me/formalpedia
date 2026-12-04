-- Prove2me | Theorems.hex_3f.hex_b8.Thm_Formalism_FourierDecayAlt_P_germ_rate_bound_of_split
-- name    : Formalism.FourierDecayAlt.P.germ_rate_bound_of_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:52:27.481121+00:00
-- url     : https://prove2.me/theorems/3fb880d4-8fe1-5c78-9fae-05626d1f6c0a
-- title:
--   P: germ rate bound of split
-- statement:
--   The P construction uses the germ rate bound of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermRateSplit.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermRateSplit.lean#L78-L80

import Definitions.hex_4e.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermPartsCompactSupport
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem Formalism.FourierDecayAlt.P.germ_rate_bound_of_split :
    Formalism.FourierDecayAlt.P.GermRateSplit.GermRateLowB → Formalism.FourierDecayAlt.P.GermRateSplit.GermRateTopB → Formalism.FourierDecayAlt.P.GermFibreKernels.GermRateB := by sorry
