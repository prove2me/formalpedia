-- Prove2me | Theorems.hex_10.hex_da.Thm_GlobalTheory_PlaneSplit_span_eq_colon
-- name    : GlobalTheory.PlaneSplit.span_eq_colon
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:16:23.971845+00:00
-- url     : https://prove2.me/theorems/10dac6c3-4497-5b01-89c8-96d57d50fc55
-- title:
--   Plane Split: span eq colon
-- statement:
--   The Plane Split construction uses the span eq colon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L44-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L44-L68

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_71.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.PlaneSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.PlaneSplit.span_eq_colon (P N : Submodule (𝓞 E) E) (β : E) (hβ : star β = β) (hβ0 : β ≠ 0) (hfg : P.FG)
    (hne : P ≠ ⊥) (hN : ∀ t, t ∈ N ↔ ∀ a ∈ P, IsIntegral ℤ (star a * β * t)) (c : E) :
    c ∈ Submodule.span (𝓞 E) {t | ∃ x ∈ N, ∃ y ∈ N, t = star x * β * y} ↔ ∀ a ∈ P, c * a ∈ N := by sorry
