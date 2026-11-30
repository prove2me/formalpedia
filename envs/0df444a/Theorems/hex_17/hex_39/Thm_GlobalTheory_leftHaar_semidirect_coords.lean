-- Prove2me | Theorems.hex_17.hex_39.Thm_GlobalTheory_leftHaar_semidirect_coords
-- name    : GlobalTheory.leftHaar_semidirect_coords
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:32:51.553202+00:00
-- url     : https://prove2.me/theorems/173928c4-6266-446a-81ca-45181dcecc1a
-- title:
--   Global Theory: left Haar semidirect coords
-- statement:
--   The Global Theory construction uses the left Haar semidirect coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHaarMeasureNormal.lean#L8-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHaarMeasureNormal.lean#L8-L137

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHaarMeasureNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
open Set Topology

theorem GlobalTheory.leftHaar_semidirect_coords : ∀ (G M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (Q N : Subgroup G),
    IsClosed (Q : Set G) → IsClosed (N : Set G) → N ≤ Q → (∀ q ∈ Q, ∀ u ∈ N, q * u * q⁻¹ ∈ N) → ∀ m : M →* G, Continuous m →
    (∀ x, m x ∈ Q) → (∀ q ∈ Q, ∃! z : N × M, q = z.1.1 * m z.2) → ∀ (μN : Measure N) (μM : Measure M) [μN.IsHaarMeasure]
    [μM.IsHaarMeasure] (d : M → ENNReal), Continuous d → (∀ x y, d (x * y) = d x * d y) → (∀ x, d x ≠ 0 ∧ d x ≠ ⊤) →
    (∀ x (f : G → ENNReal), Measurable f → ∫⁻ u, f (m x * u.1 * (m x)⁻¹) ∂μN = d x * ∫⁻ u, f u.1 ∂μN) →
    ∃ ν : Measure Q, ν.IsHaarMeasure ∧ ∀ φ : G → ENNReal, Measurable φ → ∫⁻ q, φ q.1 ∂ν = ∫⁻ x, ∫⁻ u, φ (u.1 * m x) * d x ∂μN ∂μM := by sorry
