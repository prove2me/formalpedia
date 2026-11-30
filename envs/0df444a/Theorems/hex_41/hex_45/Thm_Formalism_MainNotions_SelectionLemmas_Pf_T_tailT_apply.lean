-- Prove2me | Theorems.hex_41.hex_45.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_tailT_apply
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.tailT_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:04:45.258307+00:00
-- url     : https://prove2.me/theorems/41455f5f-7d61-45dc-95b2-5a37c32de7b6
-- title:
--   T: tail T apply
-- statement:
--   The T construction uses the tail T apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TailTGlueT.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TailTGlueT.lean#L24-L26

import Definitions.hex_ab.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeA
import Definitions.hex_3f.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TailTGlueT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.tailT_apply (t : ℕ) (ht : t ≤ r) (la : Fin (r + K) → ℤ) (l : Fin (K + t)) :
    tailT t la l = la ⟨(r - t) + l.val, by have := l.2; omega⟩ := by sorry
