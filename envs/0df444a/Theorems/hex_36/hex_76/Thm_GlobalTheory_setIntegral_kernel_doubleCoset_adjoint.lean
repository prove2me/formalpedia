-- Prove2me | Theorems.hex_36.hex_76.Thm_GlobalTheory_setIntegral_kernel_doubleCoset_adjoint
-- name    : GlobalTheory.setIntegral_kernel_doubleCoset_adjoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:53.560537+00:00
-- url     : https://prove2.me/theorems/3676dd9c-9752-52ff-8161-bb43f6757b05
-- title:
--   Global Theory: set Integral kernel double Coset adjoint
-- statement:
--   The Global Theory construction uses the set Integral kernel double Coset adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegrableOnFundamentalDomainMulRight.lean#L40-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegrableOnFundamentalDomainMulRight.lean#L40-L92

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_88.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegrableOnFundamentalDomainMulRight
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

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

theorem GlobalTheory.setIntegral_kernel_doubleCoset_adjoint :
    ∀ {G H : Type} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (Γ K : Subgroup H) [Countable Γ] (𝓕 : Set H) (x : H) (A A' : Finset H) (Kn : G → H → ℂ) (F : H → ℂ) (n : ℕ) (c : ℕ → ℂ) (B : ℕ → Finset G), IsFundamentalDomain Γ 𝓕 μ → (∀ a ∈ A, ∃ k₁ ∈ K, ∃ k₂ ∈ K, a = k₁ * x * k₂) → (∀ a ∈ A', ∃ k₁ ∈ K, ∃ k₂ ∈ K, a = k₁ * x⁻¹ * k₂) → A.card = A'.card → (∀ γ ∈ Γ, ∀ h, F (γ * h) = F h) → (∀ k ∈ K, ∀ h, F (h * k) = F h) → (∀ g, ∀ γ ∈ Γ, ∀ h, Kn g (γ * h) = Kn g h) → (∀ g, ∀ k ∈ K, ∀ h, Kn g (h * k) = Kn g h) → (∀ g y, IntegrableOn (fun h => Kn g h * F (h * y)) 𝓕 μ) → (∀ g h, ∑ a ∈ A', Kn g (h * a) = ∑ j ∈ Finset.range n, c j * ∑ b ∈ B j, Kn (g * b) h) → ∀ g, ∫ h in 𝓕, Kn g h * ∑ a ∈ A, F (h * a) ∂μ = ∑ j ∈ Finset.range n, c j * ∑ b ∈ B j, ∫ h in 𝓕, Kn (g * b) h * F h ∂μ := by sorry
