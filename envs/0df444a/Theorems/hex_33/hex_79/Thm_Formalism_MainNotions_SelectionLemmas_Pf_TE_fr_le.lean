-- Prove2me | Theorems.hex_33.hex_79.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_fr_le
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.TE.fr_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:22:01.915247+00:00
-- url     : https://prove2.me/theorems/3379a119-99c6-4e5b-a140-060a851a0744
-- title:
--   TE: fr le
-- statement:
--   The TE construction uses the fr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CardFinRange.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CardFinRange.lean#L52-L55

import Definitions.hex_3b.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfParts
import Definitions.hex_fd.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ReflectionMemGlevCastSucc
import Mathlib
import Definitions.hex_bc.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CardFinRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) (j : ℤ) {L₁ N₁ : ℕ}
variable {F} {j}
omit [NeZero r]

theorem Formalism.MainNotions.SelectionLemmas.Pf.TE.fr_le (hV : F.Valid L₁ N₁) (J : ℤ) (i i' : ℕ) (h : i ≤ i') (hr : i' < r) : F.fr J i ≤ F.fr J i' := by sorry
