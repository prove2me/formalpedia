-- Prove2me | Theorems.hex_40.hex_91.Thm_Formalism_BasicNotions_HSpace_form_pos
-- name    : Formalism.BasicNotions.HSpace.form_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:13:57.532764+00:00
-- url     : https://prove2.me/theorems/409157b4-31d4-5390-81cd-9645b6799b78
-- title:
--   HSpace: form pos
-- statement:
--   The HSpace construction uses the form pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/PosOfIsomEmb.lean#L86-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/PosOfIsomEmb.lean#L86-L121

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.BasicNotions.HSpace.form_pos (S : HSpace E) (hS : S.SigOK) (τ : E →+* ℂ)
    (hτ : ∀ a, τ (star a) = (starRingEnd ℂ) (τ a)) (h : S.sig τ = (S.rank, 0)) (x : S.V) (hx : x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ τ (S.hT x x) = (c : ℂ) := by sorry
