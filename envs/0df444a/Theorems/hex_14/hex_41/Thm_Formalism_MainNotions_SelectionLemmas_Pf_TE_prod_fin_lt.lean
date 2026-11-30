-- Prove2me | Theorems.hex_14.hex_41.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_prod_fin_lt
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.TE.prod_fin_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:42:48.267862+00:00
-- url     : https://prove2.me/theorems/14411105-144d-575b-a480-269efa3a9f4a
-- title:
--   TE: prod fin lt
-- statement:
--   The TE construction uses the prod fin lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DistAddTwoLeOfSameVec.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DistAddTwoLeOfSameVec.lean#L75-L82

import Definitions.hex_63.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FourHundredSixteenLeA
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
import Definitions.hex_64.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DistAddTwoLeOfSameVec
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace Formalism.MainNotions.SelectionLemmas.Pf.T
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
omit [NeZero n'] [NeZero r] [NeZero K]

theorem Formalism.MainNotions.SelectionLemmas.Pf.TE.prod_fin_lt (N r : ℕ) (hr : r ≤ N) (h : ℕ → ℝ) :
    ∏ i : Fin N, (if i.val < r then h i.val else 1) = ∏ i : Fin r, h i.val := by sorry
