-- Prove2me | Theorems.hex_22.hex_5f.Thm_GlobalTheory_T_conjugation_measure_preserving_semidirect
-- name    : GlobalTheory.T.conjugation_measure_preserving_semidirect
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:32:48.433529+00:00
-- url     : https://prove2.me/theorems/225ff5d4-377b-5ce1-9e6c-8acb5ed43603
-- title:
--   T: conjugation measure preserving semidirect
-- statement:
--   The T construction uses the conjugation measure preserving semidirect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugationMeasurePreservingSemidirectStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugationMeasurePreservingSemidirectStatement.lean#L9-L10

import Mathlib
import Definitions.hex_2e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationMeasurePreservingSemidirect
import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_24.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationMeasurePreservingSemidirectStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory.SupMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conjugation_measure_preserving_semidirect : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N Q : Subgroup G), (∀ h ∈ Q ⊔ N, ∀ n ∈ N, h * n * h⁻¹ ∈ N) → ∀ (νN : Measure N), (∀ n : N, MeasurePreserving (· * n) νN νN) → MeasurePreserving (fun n : N => n⁻¹) νN νN → (∀ h ∈ Q ⊔ N, ∀ f : N → N, (∀ n, (f n : G) = h * n * h⁻¹) → MeasurePreserving f νN νN) → MeasurePreserving (fun p : ↥(Q ⊔ N) => p⁻¹) (supMeas N Q νN) (supMeas N Q νN) := by sorry
