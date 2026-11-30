-- Prove2me | Theorems.hex_39.hex_18.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_NO_drop
-- name    : Formalism.MainNotions.G.ExtremalProjector.cn_NO_drop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:33:25.172739+00:00
-- url     : https://prove2.me/theorems/39184aca-e9f4-53c2-9bc5-9c8f47cca760
-- title:
--   Extremal Projector: cn NO drop
-- statement:
--   The Extremal Projector construction uses the cn NO drop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNODrop.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNODrop.lean#L41-L61

import Definitions.hex_01.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_IdxOfAppendSecond
import Definitions.hex_92.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNODrop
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
variable {n : ℕ}

theorem Formalism.MainNotions.G.ExtremalProjector.cn_NO_drop {j : ℕ} {lF lG : List (Fin n × Fin n)} (h : NO n j (lF ++ lG)) (hF : ∀ r ∈ lF, r.1.val = j)
    (hG : ∀ r ∈ lG, r.1.val ≠ j) : NO n (j + 1) lG := by sorry
