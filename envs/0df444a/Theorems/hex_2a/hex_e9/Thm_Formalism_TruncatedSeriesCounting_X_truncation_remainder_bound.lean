-- Prove2me | Theorems.hex_2a.hex_e9.Thm_Formalism_TruncatedSeriesCounting_X_truncation_remainder_bound
-- name    : Formalism.TruncatedSeriesCounting.X.truncation_remainder_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:46:38.688222+00:00
-- url     : https://prove2.me/theorems/2ae9135e-d86f-4567-a779-b0dc73a398f1
-- title:
--   X: truncation remainder bound
-- statement:
--   The X construction uses the truncation remainder bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/TruncationRemainderBound.lean#L6-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/TruncationRemainderBound.lean#L6-L55

import Mathlib
import Definitions.hex_4f.hex_31.Def_Formalism_TruncatedSeriesCounting_StatementX
import Definitions.hex_ca.hex_02.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_TruncationRemainderBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.X

theorem Formalism.TruncatedSeriesCounting.X.truncation_remainder_bound : TruncRem1 := by sorry
