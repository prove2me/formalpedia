-- Prove2me | Theorems.hex_17.hex_03.Thm_Formalism_MainNotions_ColumnSystems_Pf_restNotKeptWt_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restNotKeptWt_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:48.529136+00:00
-- url     : https://prove2.me/theorems/17033ec3-20f5-5c81-bbd3-f9d715c68f67
-- title:
--   Pf: rest Not Kept Wt of
-- statement:
--   The Pf construction uses the rest Not Kept Wt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean#L153-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean#L153-L154

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.restNotKeptWt_of (hW : WtBoundAt) (hB : RestBracket) : RestNotKeptWt := by sorry
