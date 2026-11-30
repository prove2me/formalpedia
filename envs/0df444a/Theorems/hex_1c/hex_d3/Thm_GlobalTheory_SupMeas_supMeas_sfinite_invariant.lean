-- Prove2me | Theorems.hex_1c.hex_d3.Thm_GlobalTheory_SupMeas_supMeas_sfinite_invariant
-- name    : GlobalTheory.SupMeas.supMeas_sfinite_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:24:17.027563+00:00
-- url     : https://prove2.me/theorems/1cd33040-e58b-4b15-ba51-c41b0df01361
-- title:
--   Sup Meas: sup Meas sfinite invariant
-- statement:
--   The Sup Meas construction uses the sup Meas sfinite invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectQuotientMeasureConjugationInvariant.lean#L9-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectQuotientMeasureConjugationInvariant.lean#L9-L78

import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_f0.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectQuotientMeasureConjugationInvariant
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
open GlobalTheory GlobalTheory.SupMeas

theorem GlobalTheory.SupMeas.supMeas_sfinite_invariant : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N Q : Subgroup G), (∀ h ∈ Q ⊔ N, ∃ n ∈ N, ∃ q ∈ Q, n * q = h) → ∀ [Countable Q], (∀ h ∈ Q ⊔ N, ∀ n ∈ N, h * n * h⁻¹ ∈ N) → ∀ (νN : Measure N) [SFinite νN], (∀ n : N, MeasurePreserving (· * n) νN νN) → (∀ h ∈ Q ⊔ N, ∀ f : N → N, (∀ n, (f n : G) = h * n * h⁻¹) → MeasurePreserving f νN νN) → SFinite (supMeas N Q νN) ∧ ∀ h : ↥(Q ⊔ N), MeasurePreserving (h * ·) (supMeas N Q νN) (supMeas N Q νN) := by sorry
