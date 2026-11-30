-- Prove2me | Theorems.hex_22.hex_54.Thm_Formalism_MainNotions_flipOneThree_Pf_card_first_window
-- name    : Formalism.MainNotions.flipOneThree.Pf.card_first_window
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:14:38.157353+00:00
-- url     : https://prove2.me/theorems/2254b254-1973-5ec6-9724-bce48850b632
-- title:
--   Pf: card first window
-- statement:
--   The Pf construction uses the card first window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ThresholdFinalFacts.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ThresholdFinalFacts.lean#L19-L20

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
import Definitions.hex_8e.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdFinalFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.card_first_window (X : Dat) : (X.Wa 0).card = X.ua + 1 - X.a := by sorry
