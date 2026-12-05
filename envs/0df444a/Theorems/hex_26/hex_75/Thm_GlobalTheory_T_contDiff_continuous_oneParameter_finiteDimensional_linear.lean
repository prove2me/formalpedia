-- Prove2me | Theorems.hex_26.hex_75.Thm_GlobalTheory_T_contDiff_continuous_oneParameter_finiteDimensional_linear
-- name    : GlobalTheory.T.contDiff_continuous_oneParameter_finiteDimensional_linear
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:25:54.825926+00:00
-- url     : https://prove2.me/theorems/267570e3-f304-5e73-b22d-550f06a215e2
-- title:
--   T: cont Diff continuous one Parameter finite Dimensional linear
-- statement:
--   The T construction uses the cont Diff continuous one Parameter finite Dimensional linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContDiffContinuousOneParameterFiniteDimensionalLStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContDiffContinuousOneParameterFiniteDimensionalLStatement.lean#L7-L10

import Mathlib
import Definitions.hex_14.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffContinuousOneParameterFiniteDimensionalL
import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_4c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffContinuousOneParameterFiniteDimensionalLStatement
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.contDiff_continuous_oneParameter_finiteDimensional_linear : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (A : ℝ → W →ₗ[ℝ] W),
    (∀ w, Continuous fun t => A t w) → (∀ s t, A (s + t) = (A s).comp (A t)) → A 0 = LinearMap.id →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => LinearMap.toContinuousLinearMap (A t)) := by sorry
