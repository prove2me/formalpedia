-- Prove2me | Theorems.hex_40.hex_96.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_la_lt
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_la_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:46:25.55953+00:00
-- url     : https://prove2.me/theorems/4096a191-5c49-5cec-810d-6a2fd854ee49
-- title:
--   Pf: sum la lt
-- statement:
--   The Pf construction uses the sum la lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DivMulSubLeDivSubDiv.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DivMulSubLeDivSubDiv.lean#L67-L77

import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Definitions.hex_f7.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DivMulSubLeDivSubDiv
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_la_lt (hX : X.Hyp p K) (la : Fin n' → Fin (r + K) → ℕ) (hla : la ∈ X.LA p K) (j x : ℤ)
    (hx : x ∈ X.toLate j) : ∑ c, la (posOf n' x) c < (r + K) * X.Pz p K j x := by sorry
