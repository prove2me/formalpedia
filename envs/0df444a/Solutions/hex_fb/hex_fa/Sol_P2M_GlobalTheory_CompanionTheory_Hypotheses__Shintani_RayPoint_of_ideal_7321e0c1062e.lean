-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_of_ideal_7321e0c1062e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:43:10.651692+00:00
-- url     : https://prove2.me/submissions/0a63122e-c7c7-444f-9d3a-290de99ae6ef

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
namespace RayPoint
theorem _root_.solution {𝔣 𝔞 𝔟 I : Ideal (𝓞 F)} {x₀ : 𝓞 F} (hx0 : x₀ ≠ 0) (hx1 : x₀ - 1 ∈ 𝔣)
    (hxp : TotPos F (x₀ : F)) (hab : 𝔞 * 𝔟 = Ideal.span {x₀}) (hI : RayRel F 𝔣 I 𝔞) :
    ∃ ξ : 𝓞 F, RayPoint 𝔣 𝔟 ξ ∧ I * 𝔟 = Ideal.span {ξ} := by
  obtain ⟨a, b, ha, hb, ha1, hb1, hp, e⟩ := hI
  have e1 : Ideal.span {a} * (I * 𝔟) = Ideal.span {b * x₀} := by
    rw [← mul_assoc, e, mul_assoc, hab, Ideal.span_singleton_mul_span_singleton]
  obtain ⟨ξ, hξ, hξe⟩ := Ideal.mem_span_singleton_mul.1 (e1 ▸ Ideal.mem_span_singleton_self (b * x₀))
  have e2 : I * 𝔟 = Ideal.span {ξ} := by
    rw [← Ideal.span_singleton_mul_right_inj ha, e1, ← hξe, Ideal.span_singleton_mul_span_singleton]
  refine ⟨ξ, ⟨(Ideal.mul_le_right : I * 𝔟 ≤ 𝔟) hξ, ?_, fun σ => ?_⟩, e2⟩
  · have : ξ - 1 = (b * (x₀ - 1) + (b - 1) - (a - 1)) - (a - 1) * (ξ - 1) := by linear_combination hξe
    rw [this]
    exact 𝔣.sub_mem (𝔣.sub_mem (𝔣.add_mem (𝔣.mul_mem_left _ hx1) hb1) ha1) (𝔣.mul_mem_right _ ha1)
  · have e3 : σ (a : F) * σ (ξ : F) = σ (b : F) * σ (x₀ : F) := by
      have : (a : F) * (ξ : F) = (b : F) * (x₀ : F) := congrArg (fun z : 𝓞 F => (z : F)) hξe
      have h2 := congrArg σ this
      rwa [map_mul, map_mul] at h2
    exact (mul_pos_iff_of_pos_left (hp σ).1).1 (e3 ▸ mul_pos (hp σ).2 (hxp σ))
end RayPoint
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
