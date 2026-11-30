-- Prove2me | solution 1 for GlobalTheory.T.unfold_integral_fundamental_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:07.412051+00:00
-- url     : https://prove2.me/submissions/774e376d-56f0-4b35-a833-6bad3d939506

import Mathlib
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldIntegralFundamentalDomain
import Mathlib
import Definitions.hex_b1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldIntegralFundamentalDomainStatement
import Theorems.hex_9b.hex_0c.Thm_GlobalTheory_UnfoldOrbits_integral_mul_tsum_eq_zero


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
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant] (𝓕 : Set G) (Q : Type) [Countable Q]
    (act : Q → Γ → Q) (T : Q → G → ℂ) (f : G → ℂ),
    IsFundamentalDomain Γ 𝓕 μ → (∀ q, act q 1 = q) → (∀ q a b, act (act q a) b = act q (a * b)) →
    (∀ q (δ : Γ) x, T q ((δ : G) * x) = T (act q δ) x) → (∀ q, AEStronglyMeasurable (T q) μ) →
    (∀ δ ∈ Γ, ∀ x, f (δ * x) = f x) → AEStronglyMeasurable f μ →
    ∫⁻ x in 𝓕, ‖f x‖ₑ * ∑' q, ‖T q x‖ₑ ∂μ ≠ ⊤ →
    (∀ q (S : Subgroup G), (∀ g, g ∈ S ↔ ∃ hg : g ∈ Γ, act q ⟨g, hg⟩ = q) → ∀ D : Set G, IsFundamentalDomain S D μ →
      IntegrableOn (fun x => f x * T q x) D μ → ∫ x in D, f x * T q x ∂μ = 0) →
    ∫ x in 𝓕, f x * ∑' q, T q x ∂μ = 0 := by
  first | exact @GlobalTheory.UnfoldOrbits.integral_mul_tsum_eq_zero | exact GlobalTheory.UnfoldOrbits.integral_mul_tsum_eq_zero | (intros; apply GlobalTheory.UnfoldOrbits.integral_mul_tsum_eq_zero <;> assumption)
end _root_.GlobalTheory.T
