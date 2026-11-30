-- Prove2me | Theorems.hex_13.hex_3d.Thm_Formalism_MainNotions_Pf14_de_pos_of
-- name    : Formalism.MainNotions.Pf14.de_pos_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:38:34.672921+00:00
-- url     : https://prove2.me/theorems/133d6ae6-d370-503b-a288-e54041fd7fca
-- title:
--   Pf14: de pos of
-- statement:
--   The Pf14 construction uses the de pos of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/FramesOf.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/FramesOf.lean#L16-L23

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.Pf14.de_pos_of {L₂ : ℕ} {de : ℝ} (h : L₂ < goodU de) : 0 < de := by sorry
