-- Prove2me | solution 1 for GlobalTheory.T.quotient_measure_semidirect_closed_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:12:35.682293+00:00
-- url     : https://prove2.me/submissions/18aa1719-1021-4714-944e-10d5b85c70e1

import Mathlib
import Definitions.hex_ae.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureSemidirectClosedSubgroup
import Mathlib
import Definitions.hex_20.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureSemidirectClosedSubgroupStatement
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_09.hex_1e.Thm_GlobalTheory_semiHaar_exists_fd_setIntegral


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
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
        ∫ x in 𝓡, φ x ∂κ = ∫ h in 𝓕, ∫ m in 𝓐, φ (m.1 * s h) ∂ν ∂μ := by
  first | exact @GlobalTheory.semiHaar_exists_fd_setIntegral | exact GlobalTheory.semiHaar_exists_fd_setIntegral | (intros; apply GlobalTheory.semiHaar_exists_fd_setIntegral <;> assumption)
end _root_.GlobalTheory.T
