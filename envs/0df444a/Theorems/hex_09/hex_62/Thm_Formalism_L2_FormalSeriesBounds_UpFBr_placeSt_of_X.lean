-- Prove2me | Theorems.hex_09.hex_62.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_placeSt_of_X
-- name    : Formalism.L2.FormalSeriesBounds.UpFBr.placeSt_of_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:29.133354+00:00
-- url     : https://prove2.me/theorems/09629bb3-b883-43c7-b4bf-e1384d0f9246
-- title:
--   Up FBr: place St of X
-- statement:
--   The Up FBr construction uses the place St of X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrPlB.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrPlB.lean#L14-L17

import Definitions.hex_3d.hex_c8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrS
import Definitions.hex_b2.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrPl
import Definitions.hex_d1.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrPlB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs

theorem Formalism.L2.FormalSeriesBounds.UpFBr.placeSt_of_X (h : Pl.PlaceCriterionOfIdempotent) : PlaceSt := by sorry
