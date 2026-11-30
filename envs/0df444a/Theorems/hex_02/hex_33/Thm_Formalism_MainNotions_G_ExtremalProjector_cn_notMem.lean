-- Prove2me | Theorems.hex_02.hex_33.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_notMem
-- name    : Formalism.MainNotions.G.ExtremalProjector.cn_notMem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:54:51.43128+00:00
-- url     : https://prove2.me/theorems/02335710-93cd-418c-bd7a-991b7b769faf
-- title:
--   Extremal Projector: cn not Mem
-- statement:
--   The Extremal Projector construction uses the cn not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnStepsTail.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnStepsTail.lean#L11-L17

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_06.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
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

theorem Formalism.MainNotions.G.ExtremalProjector.cn_notMem {l1 l2 : List α} (h : (l1 ++ l2).Nodup) {x : α} (hx : x ∈ l2) : x ∉ l1 := by sorry
