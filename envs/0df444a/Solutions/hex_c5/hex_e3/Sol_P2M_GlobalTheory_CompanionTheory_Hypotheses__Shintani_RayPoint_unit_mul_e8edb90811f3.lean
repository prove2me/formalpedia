-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_unit_mul_e8edb90811f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:43:11.273028+00:00
-- url     : https://prove2.me/submissions/19685869-f544-4162-a808-7048908cc716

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
theorem _root_.solution {𝔣 𝔟 : Ideal (𝓞 F)} {ξ : 𝓞 F} (h : RayPoint 𝔣 𝔟 ξ) {u : (𝓞 F)ˣ} (hu : u ∈ congUnits 𝔣) :
    RayPoint 𝔣 𝔟 ((u : 𝓞 F) * ξ) := by
  refine ⟨𝔟.mul_mem_left _ h.1, ?_, fun σ => ?_⟩
  · have : (u : 𝓞 F) * ξ - 1 = (u : 𝓞 F) * (ξ - 1) + ((u : 𝓞 F) - 1) := by ring
    rw [this]
    exact 𝔣.add_mem (𝔣.mul_mem_left _ h.2.1) hu.1
  · have e1 : (((u : 𝓞 F) * ξ : 𝓞 F) : F) = ((u : 𝓞 F) : F) * (ξ : F) := rfl
    rw [e1, map_mul]
    exact mul_pos (hu.2 σ) (h.2.2 σ)
end RayPoint
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
