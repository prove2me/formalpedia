-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Mu.reps_image_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:10.216762+00:00
-- url     : https://prove2.me/submissions/058edcab-0844-4cb3-94b4-a43279eafc1a

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}
namespace Formalism.L2.PairingIndexBounds.Eq.Mu
theorem _root_.solution {M Λ Λ' : AddSubgroup V} {S : Finset V} (hS : IsReps M Λ S) (σ : V →+ V)
    (hσσ : ∀ x, σ (σ x) = x) (hΛ : ∀ x ∈ Λ, σ x ∈ Λ') (hΛ' : ∀ x ∈ Λ', σ x ∈ Λ) (hM : ∀ x ∈ M, σ x ∈ M) :
    IsReps M Λ' (S.image σ) := by
  obtain ⟨h1, h2, h3⟩ := hS
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    exact hΛ x (h1 x hx)
  · intro w hw w' hw' hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw'
    have := hM _ hd
    rw [map_sub, hσσ, hσσ] at this
    rw [h2 x hx x' hx' this]
  · intro y hy
    obtain ⟨x, hx, hd⟩ := h3 (σ y) (hΛ' y hy)
    refine ⟨σ x, Finset.mem_image.2 ⟨x, hx, rfl⟩, ?_⟩
    have := hM _ hd
    rwa [map_sub, hσσ] at this
end Formalism.L2.PairingIndexBounds.Eq.Mu
