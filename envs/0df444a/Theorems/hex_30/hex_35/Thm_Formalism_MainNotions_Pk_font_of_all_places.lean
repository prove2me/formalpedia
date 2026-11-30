-- Prove2me | Theorems.hex_30.hex_35.Thm_Formalism_MainNotions_Pk_font_of_all_places
-- name    : Formalism.MainNotions.Pk.font_of_all_places
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:13:41.238895+00:00
-- url     : https://prove2.me/theorems/3035d4c4-fb69-46bd-a753-1d573f3614cc
-- title:
--   Pk: font of all places
-- statement:
--   The Pk construction uses the font of all places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/ContinuousHom.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/ContinuousHom.lean#L12-L13

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_96.hex_20.Def_Formalism_SharpRestriction_SmoothDesignExistence_ContinuousHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N

theorem Formalism.MainNotions.Pk.font_of_all_places {D : D7} (h : FontAll D) (i : D.nd.Loc) : TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL i := by sorry
