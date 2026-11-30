-- Prove2me | Theorems.hex_3e.hex_64.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_idx_lt
-- name    : Formalism.MainNotions.G.ExtremalProjector.cn_idx_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:35:48.691633+00:00
-- url     : https://prove2.me/theorems/3e64a64d-03a3-5400-9812-3b85fefe56b6
-- title:
--   Extremal Projector: cn idx lt
-- statement:
--   The Extremal Projector construction uses the cn idx lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/IdxOfAppendSecond.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/IdxOfAppendSecond.lean#L36-L49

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

theorem Formalism.MainNotions.G.ExtremalProjector.cn_idx_lt (l1 l2 : List α) (u : α) (hu : u ∈ l1) : (l1 ++ l2).idxOf u < l1.length := by sorry
