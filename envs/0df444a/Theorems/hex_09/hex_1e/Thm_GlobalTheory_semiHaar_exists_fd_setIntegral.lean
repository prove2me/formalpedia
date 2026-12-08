-- Prove2me | Theorems.hex_09.hex_1e.Thm_GlobalTheory_semiHaar_exists_fd_setIntegral
-- name    : GlobalTheory.semiHaar_exists_fd_setIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T20:58:49.904065+00:00
-- url     : https://prove2.me/theorems/091ece0d-6110-53fa-9248-be54b912d656
-- title:
--   Global Theory: semi Haar exists fd set Integral
-- statement:
--   The Global Theory construction uses the semi Haar exists fd set Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMeasureSemidirectClosedSubgroup.lean#L9-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMeasureSemidirectClosedSubgroup.lean#L9-L104

import Mathlib
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne
import Definitions.hex_ae.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureSemidirectClosedSubgroup
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Function GlobalTheory.MixPer GlobalTheory.SemiHaar
open scoped Pointwise NNReal ENNReal
open GlobalTheory

theorem GlobalTheory.semiHaar_exists_fd_setIntegral : ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (N R : Subgroup G) (s : H →* G), IsClosed (N : Set G) → Continuous s → (∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N) →
    N ⊔ s.range = R → (∃ p : R → H, Continuous p ∧ ∀ (h : H) (n : N) (hm : n.1 * s h ∈ R), p ⟨n.1 * s h, hm⟩ = h) →
    ∀ (Γ : Subgroup G) [Countable Γ] (Λ : Subgroup H) [Countable Λ], (∀ n ∈ N, ∀ h, n * s h ∈ Γ ↔ n ∈ Γ ∧ h ∈ Λ) →
    ∀ (K : Set H), IsCompact K → (∀ h, ∃ δ ∈ Λ, δ * h ∈ K) →
    ∀ (μ : Measure H) [μ.IsHaarMeasure] (𝓕 : Set H), IsFundamentalDomain Λ 𝓕 μ → μ 𝓕 = 1 →
    ∀ (ν : Measure N) [ν.IsHaarMeasure] (𝓐 : Set N), IsFundamentalDomain (Γ.subgroupOf N) 𝓐 ν → ν 𝓐 = 1 →
    ∃ (κ : Measure R) (𝓡 : Set R), κ.IsHaarMeasure ∧ IsFundamentalDomain (Γ.subgroupOf R) 𝓡 κ ∧ κ 𝓡 = 1 ∧
      ∀ φ : G → ℂ, Continuous φ → (∃ C, ∀ x ∈ R, ‖φ x‖ ≤ C) →
        ∫ x in 𝓡, φ x ∂κ = ∫ h in 𝓕, ∫ m in 𝓐, φ (m.1 * s h) ∂ν ∂μ := by sorry
