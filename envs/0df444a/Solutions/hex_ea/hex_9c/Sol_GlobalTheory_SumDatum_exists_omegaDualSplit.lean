-- Prove2me | solution 1 for GlobalTheory.SumDatum.exists_omegaDualSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:33:35.761212+00:00
-- url     : https://prove2.me/submissions/be4b84a5-a0a4-409a-9c4d-6f92e68c4ac5

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_d2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSandwichDatumBlockSumStatement
import Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedOfIntegers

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
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.SumDatum
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G G₁ G₂ : PDivGroup p O}
  (i₁ : G₁ ⟶ G) (i₂ : G₂ ⟶ G) (q₁ : G ⟶ G₁) (q₂ : G ⟶ G₂)
include i₁ i₂
namespace GlobalTheory.SumDatum
theorem _root_.solution (h₁ : i₁ ≫ q₁ = 𝟙 _) (h₂ : i₂ ≫ q₂ = 𝟙 _) (h₁₂ : i₁ ≫ q₂ = 0)
    (h₂₁ : i₂ ≫ q₁ = 0) (h : q₁ ≫ i₁ + q₂ ≫ i₂ = 𝟙 _) :
    ∃ W : G.dual.omega ≃ₗ[O] G₁.dual.omega × G₂.dual.omega,
      ∀ w, W w = (omegaDualMap G G₁ q₁ w, omegaDualMap G G₂ q₂ w) :=
  ⟨splitEquiv (omegaDualMap G₁ G i₁) (omegaDualMap G₂ G i₂) (omegaDualMap G G₁ q₁)
    (omegaDualMap G G₂ q₂)
    (fun x => by
      have := LinearMap.congr_fun (omegaDualMap_comp i₁ q₁) x
      rw [h₁, omegaDualMap_id] at this; exact this.symm)
    (fun x => by
      have := LinearMap.congr_fun (omegaDualMap_comp i₂ q₂) x
      rw [h₂, omegaDualMap_id] at this; exact this.symm)
    (fun x => by
      have := LinearMap.congr_fun (omegaDualMap_comp i₁ q₂) x
      rw [h₁₂, map_zero] at this; exact this.symm)
    (fun x => by
      have := LinearMap.congr_fun (omegaDualMap_comp i₂ q₁) x
      rw [h₂₁, map_zero] at this; exact this.symm)
    (fun x => by
      have := LinearMap.congr_fun (congrArg (omegaDualMap G G) h) x
      rw [map_add, omegaDualMap_comp, omegaDualMap_comp, omegaDualMap_id] at this; exact this),
    fun _ => rfl⟩
end GlobalTheory.SumDatum
