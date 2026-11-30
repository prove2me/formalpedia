-- Prove2me | Theorems.hex_02.hex_57.Thm_GlobalTheory_T_besselOpNormPowerIntegral_lt_top_closedSubgroup
-- name    : GlobalTheory.T.besselOpNormPowerIntegral_lt_top_closedSubgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:41.504677+00:00
-- url     : https://prove2.me/theorems/0257c61c-356c-5759-86de-9335dbfc0ad3
-- title:
--   T: bessel Op Norm Power Integral lt top closed Subgroup
-- statement:
--   The T construction uses the bessel Op Norm Power Integral lt top closed Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOpNormPowerIntegralLtTopClosedSubgroupStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOpNormPowerIntegralLtTopClosedSubgroupStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.besselOpNormPowerIntegral_lt_top_closedSubgroup : ∀ (k r : ℕ) (S : Set (Mat k r)) (μ : Measure (Mt k r)) (A : ℝ), IsClosedSub k r S → IsHaarOn S μ → 2 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 < A → normInt μ A < ⊤ := by sorry
