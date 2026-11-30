-- Prove2me | Theorems.hex_2e.hex_be.Thm_GlobalTheory_T_measurableSet_iwasawa_slice_of_transversal
-- name    : GlobalTheory.T.measurableSet_iwasawa_slice_of_transversal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:34:09.253851+00:00
-- url     : https://prove2.me/theorems/2ebe92a4-d3d3-580b-8404-a6c3f925d4c8
-- title:
--   T: measurable Set iwasawa slice of transversal
-- statement:
--   The T construction uses the measurable Set iwasawa slice of transversal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetIwasawaSliceOfTransversalStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetIwasawaSliceOfTransversalStatement.lean#L5-L6

import Mathlib
import Definitions.hex_4e.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetIwasawaSliceOfTransversal
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetIwasawaSliceOfTransversalStatement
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

theorem GlobalTheory.T.measurableSet_iwasawa_slice_of_transversal : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G] (N M K : Subgroup G) (σ : G → G), MeasurableSet (N : Set G) → MeasurableSet (M : Set G) → MeasurableSet (K : Set G) → Measurable σ → (∀ x, σ x * x⁻¹ ∈ K ⊓ M) → (∀ l ∈ K ⊓ M, ∀ x, σ (l * x) = σ x) → (∀ m ∈ M, ∀ u ∈ N, m * u * m⁻¹ ∈ N) → (∀ u ∈ N, ∀ m ∈ M, u * m ∈ K → u = 1) → ∀ DN DM : Set G, MeasurableSet DN → MeasurableSet DM → ∃ D : Set G, MeasurableSet D ∧ ∀ u ∈ N, ∀ m ∈ M, ∀ k ∈ K, (u * m * k ∈ D ↔ u ∈ DN ∧ m * (k * (σ k)⁻¹) ∈ DM) := by sorry
