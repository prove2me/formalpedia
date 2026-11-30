-- Prove2me | Theorems.hex_3d.hex_54.Thm_Formalism_MainNotions_SelectionLemmas_Pf_posOf_add_mul
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.posOf_add_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:49:51.830369+00:00
-- url     : https://prove2.me/theorems/3d545868-5a1d-48bc-9fb8-b69b1aea07a4
-- title:
--   Pf: pos Of add mul
-- statement:
--   The Pf construction uses the pos Of add mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CoarseLabelFactorisation.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CoarseLabelFactorisation.lean#L27-L30

import Definitions.hex_b0.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
import Definitions.hex_43.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] {F : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.posOf_add_mul (x m : ℤ) : posOf n' (x + m * n') = posOf n' x := by sorry
