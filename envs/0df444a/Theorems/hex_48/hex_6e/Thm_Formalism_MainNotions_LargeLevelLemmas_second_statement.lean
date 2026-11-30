-- Prove2me | Theorems.hex_48.hex_6e.Thm_Formalism_MainNotions_LargeLevelLemmas_second_statement
-- name    : Formalism.MainNotions.LargeLevelLemmas.second_statement
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:01:47.747185+00:00
-- url     : https://prove2.me/theorems/486ee873-8b2c-517e-bdd9-4020e8102088
-- title:
--   Large Level Lemmas: second statement
-- statement:
--   The Large Level Lemmas construction uses the second statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L15-L17

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_second_statement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas

theorem Formalism.MainNotions.LargeLevelLemmas.second_statement (D : D7) : HodgeTateFromSandwich D := by sorry
