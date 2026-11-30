-- Prove2me | Theorems.hex_3c.hex_73.Thm_GlobalTheory_T_exists_positive_averaging_function
-- name    : GlobalTheory.T.exists_positive_averaging_function
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:20:26.076944+00:00
-- url     : https://prove2.me/theorems/3c734bd0-ed45-5542-80dd-ad0410f9771a
-- title:
--   T: exists positive averaging function
-- statement:
--   The T construction uses the exists positive averaging function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPositiveAveragingFunctionStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPositiveAveragingFunctionStatement.lean#L7-L11

import Mathlib
import Definitions.hex_37.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveAveragingFunction
import Mathlib
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveAveragingFunctionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_positive_averaging_function : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (P K : Subgroup G) (μP : Measure P),
    IsClosed (P : Set G) → IsCompact (K : Set G) → μP.IsHaarMeasure → (∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) →
    ∃ b : G → ℝ≥0∞, Measurable b ∧ ∀ g : G, (∫⁻ q : P, b ((q : G) * g) ∂μP) ≠ 0 ∧ (∫⁻ q : P, b ((q : G) * g) ∂μP) ≠ ∞ := by sorry
