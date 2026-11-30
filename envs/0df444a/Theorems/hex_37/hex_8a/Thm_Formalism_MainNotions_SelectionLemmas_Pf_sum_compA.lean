-- Prove2me | Theorems.hex_37.hex_8a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_compA
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_compA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:45:36.033861+00:00
-- url     : https://prove2.me/theorems/378ab126-751d-57c7-a1ae-5b1ba964d2f1
-- title:
--   Pf: sum comp A
-- statement:
--   The Pf construction uses the sum comp A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrameZeroStrictMono.lean#L147-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrameZeroStrictMono.lean#L147-L217

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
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
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_compA (hX : X.Hyp p K) (hLa : (1088 : ℝ) ≤ X.CLa) (hk : (1088 : ℝ) ≤ X.Ck) (t : Fin n')
    (ht : t ∈ X.F.TT) : sumBin r K (X.deg t) * (1 - 5 / X.Y) ≤ sumBin r K (X.a' p K t) := by sorry
