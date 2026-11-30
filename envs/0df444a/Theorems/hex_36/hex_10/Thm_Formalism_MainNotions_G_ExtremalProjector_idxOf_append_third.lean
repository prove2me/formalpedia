-- Prove2me | Theorems.hex_36.hex_10.Thm_Formalism_MainNotions_G_ExtremalProjector_idxOf_append_third
-- name    : Formalism.MainNotions.G.ExtremalProjector.idxOf_append_third
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:08:47.90615+00:00
-- url     : https://prove2.me/theorems/36100e4b-1a8d-5e3d-836b-e496307a3b74
-- title:
--   Extremal Projector: idx Of append third
-- statement:
--   The Extremal Projector construction uses the idx Of append third property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/IdxOfAppendSecond.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/IdxOfAppendSecond.lean#L31-L34

import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
import Definitions.hex_01.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_IdxOfAppendSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {α : Type*} [BEq α] [LawfulBEq α]

theorem Formalism.MainNotions.G.ExtremalProjector.idxOf_append_third (l1 l2 : List α) (x y z : α) (hxz : x ≠ z) (hyz : y ≠ z) (hz : z ∉ l1) :
    (l1 ++ x :: y :: z :: l2).idxOf z = l1.length + 2 := by sorry
