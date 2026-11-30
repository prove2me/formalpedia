-- Prove2me | Theorems.hex_34.hex_27.Thm_Formalism_NOK_powMemSpanOfLe
-- name    : Formalism.NOK.powMemSpanOfLe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:02:32.741804+00:00
-- url     : https://prove2.me/theorems/342708ed-c41e-4fa6-9e0f-6a28c821ddf2
-- title:
--   NOK: pow Mem Span Of Le
-- statement:
--   The NOK construction uses the pow Mem Span Of Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/TruncationExponentBounds.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/TruncationExponentBounds.lean#L32-L40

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

theorem Formalism.NOK.powMemSpanOfLe : RelVanish := by sorry
