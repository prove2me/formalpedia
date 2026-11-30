-- Prove2me | Theorems.hex_36.hex_fd.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Pz_pos
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.Pz_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:19:26.10463+00:00
-- url     : https://prove2.me/theorems/36fda9c1-e95f-5957-8e43-69931cf05705
-- title:
--   Pf: Pz pos
-- statement:
--   The Pf construction uses the Pz pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumMemLaSet.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumMemLaSet.lean#L48-L48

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.Pz_pos (hp : 0 < p) (j x : ℤ) : 0 < X.Pz p K j x := by sorry
