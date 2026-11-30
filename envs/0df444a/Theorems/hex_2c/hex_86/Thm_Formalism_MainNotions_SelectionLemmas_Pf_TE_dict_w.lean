-- Prove2me | Theorems.hex_2c.hex_86.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_dict_w
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.TE.dict_w
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:17:12.267974+00:00
-- url     : https://prove2.me/theorems/2c864b93-7883-5aeb-8b8a-abf107deb78c
-- title:
--   TE: dict w
-- statement:
--   The TE construction uses the dict w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CardFinRange.lean#L241-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CardFinRange.lean#L241-L249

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.TE.dict_w (hV : F.Valid L₁ N₁) (i : Fin (segN F j)) : F.IsW j (segE F j i) ↔ i.val < r := by sorry
