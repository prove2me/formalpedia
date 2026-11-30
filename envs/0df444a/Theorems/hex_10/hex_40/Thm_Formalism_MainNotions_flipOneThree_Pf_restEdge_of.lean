-- Prove2me | Theorems.hex_10.hex_40.Thm_Formalism_MainNotions_flipOneThree_Pf_restEdge_of
-- name    : Formalism.MainNotions.flipOneThree.Pf.restEdge_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:03:31.090807+00:00
-- url     : https://prove2.me/theorems/1040f5f9-3628-5937-926b-c3616149cc6d
-- title:
--   Pf: rest Edge of
-- statement:
--   The Pf construction uses the rest Edge of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/EdgeIndep.lean#L68-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/EdgeIndep.lean#L68-L144

import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
import Definitions.hex_26.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeIndep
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.restEdge_of (hFun : RestFunct) : RestEdge := by sorry
