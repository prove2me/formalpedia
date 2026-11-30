-- Prove2me | Theorems.hex_14.hex_1a.Thm_Formalism_MainNotions_chosenWS_of_wall
-- name    : Formalism.MainNotions.chosenWS_of_wall
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:58:40.888269+00:00
-- url     : https://prove2.me/theorems/141a8333-e0b1-507c-b36a-14a4f84d3c27
-- title:
--   Main Notions: chosen WS of wall
-- statement:
--   The Main Notions construction uses the chosen WS of wall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WeightVectorSmallSharesEight.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WeightVectorSmallSharesEight.lean#L22-L31

import Definitions.hex_59.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesSeven
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.chosenWS_of_wall (h : ChosenWall Fm) : ChosenWS Fm := by sorry
