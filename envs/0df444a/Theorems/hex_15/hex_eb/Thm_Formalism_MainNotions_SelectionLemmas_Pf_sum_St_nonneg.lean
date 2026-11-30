-- Prove2me | Theorems.hex_15.hex_eb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_St_nonneg
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_St_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:52:21.371703+00:00
-- url     : https://prove2.me/theorems/15eba372-8558-4908-b0b8-6cf9715eb987
-- title:
--   Pf: sum St nonneg
-- statement:
--   The Pf construction uses the sum St nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumMemLaSet.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumMemLaSet.lean#L45-L46

import Definitions.hex_5a.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FamilyDegreesAdmissible
import Definitions.hex_48.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumMemLaSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] {X : Dat n' r} {p K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_St_nonneg (t : Fin n') : 0 ≤ X.sumSt p K t := by sorry
