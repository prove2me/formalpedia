-- Prove2me | Theorems.hex_42.hex_5f.Thm_GlobalTheory_MinpolyHeightCount_finite_and_ncard_minpoly_height_le
-- name    : GlobalTheory.MinpolyHeightCount.finite_and_ncard_minpoly_height_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T18:24:49.968893+00:00
-- url     : https://prove2.me/theorems/425fc041-6b68-42a5-b86d-0dc5c276a65e
-- title:
--   Minpoly Height Count: finite and ncard minpoly height le
-- statement:
--   The Minpoly Height Count construction uses the finite and ncard minpoly height le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteAndNcardMinpolyCoeffHeightLe.lean#L194-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteAndNcardMinpolyCoeffHeightLe.lean#L194-L246

import Mathlib
import Definitions.hex_04.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAndNcardMinpolyCoeffHeightLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open GlobalTheory GlobalTheory.MinpolyHeightCount

theorem GlobalTheory.MinpolyHeightCount.finite_and_ncard_minpoly_height_le : ∀ (F E : Type) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E], ∃ (C : ℝ) (k : ℕ), ∀ B : ℝ, 1 ≤ B →
      {x : E | ∀ j, Height.mulHeight₁ ((minpoly F x).coeff j) ≤ B}.Finite ∧
      (({x : E | ∀ j, Height.mulHeight₁ ((minpoly F x).coeff j) ≤ B}.ncard : ℕ) : ℝ) ≤
        C * B ^ k := by sorry
