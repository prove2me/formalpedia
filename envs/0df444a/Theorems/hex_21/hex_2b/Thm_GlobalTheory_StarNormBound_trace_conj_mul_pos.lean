-- Prove2me | Theorems.hex_21.hex_2b.Thm_GlobalTheory_StarNormBound_trace_conj_mul_pos
-- name    : GlobalTheory.StarNormBound.trace_conj_mul_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:14:24.26639+00:00
-- url     : https://prove2.me/theorems/212b7247-a06b-455c-981a-47670c318296
-- title:
--   Star Norm Bound: trace conj mul pos
-- statement:
--   The Star Norm Bound construction uses the trace conj mul pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsStarNormLEOfIsCMField.lean#L182-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsStarNormLEOfIsCMField.lean#L182-L200

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory
open GlobalTheory.StarNormBound
variable {E : Type} [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E)

theorem GlobalTheory.StarNormBound.trace_conj_mul_pos [IsCMField E] (x : E) (hx : x ≠ 0) :
    0 < Algebra.trace ℚ E (IsCMField.complexConj E x * x) := by sorry
