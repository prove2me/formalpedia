-- Prove2me | Theorems.hex_24.hex_c7.Thm_Formalism_MainNotions_SelectionLemmas_Pf_label_bound
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.label_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:50:30.915147+00:00
-- url     : https://prove2.me/theorems/24c73065-5cab-42b3-8933-28dad5a1141e
-- title:
--   Pf: label bound
-- statement:
--   The Pf construction uses the label bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L489-L522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L489-L522

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r} {p : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.label_bound (hX : X.Hyp p K) (l : Fin n' × Fin (r + K) →₀ ℕ) (hl : IsLabel p X.F l)
    (h0 : ∀ t, t ∉ X.F.TT → ∀ c, l (t, c) = 0) :
    (vsDeg l : ℝ) ≤ (X.F.TT.card : ℝ) * (Dat.k (r := r) K * X.Q) := by sorry
