-- Prove2me | Theorems.hex_3e.hex_c7.Thm_Formalism_NOK_scaledPowMemSpan
-- name    : Formalism.NOK.scaledPowMemSpan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:02:29.809106+00:00
-- url     : https://prove2.me/theorems/3ec74356-b7bc-4759-a2d7-ed8ba26916c4
-- title:
--   NOK: scaled Pow Mem Span
-- statement:
--   The NOK construction uses the scaled Pow Mem Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/TruncationExponentBounds.lean#L94-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/TruncationExponentBounds.lean#L94-L186

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_6b.hex_8e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaHLift
import Definitions.hex_89.hex_17.Def_Formalism_GaussValuationBounds_GaussValueContraction_TruncationExponentBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK

theorem Formalism.NOK.scaledPowMemSpan : RelCoeff := by sorry
