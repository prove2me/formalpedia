-- Prove2me | Theorems.hex_2f.hex_1d.Thm_Formalism_MainNotions_flipOneThree_Pf_prev_segPos
-- name    : Formalism.MainNotions.flipOneThree.Pf.prev_segPos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:01:32.434144+00:00
-- url     : https://prove2.me/theorems/2f1d9db8-4aab-5fab-921d-0cfcca71d552
-- title:
--   Pf: prev seg Pos
-- statement:
--   The Pf construction uses the prev seg Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/OddTops.lean#L137-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/OddTops.lean#L137-L173

import Definitions.hex_8b.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SegStartSpec
import Definitions.hex_8d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OddTops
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {n' : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.prev_segPos (TT : Finset (Fin n')) (h2 : 2 ≤ numSeg TT) (j : Fin (numSeg TT)) (i : Fin (segS TT j)) :
    dPrev TT (segPos TT j i) = (segDists TT j).get i ∧ yPrev TT (segPos TT j i) = segStart TT j := by sorry
