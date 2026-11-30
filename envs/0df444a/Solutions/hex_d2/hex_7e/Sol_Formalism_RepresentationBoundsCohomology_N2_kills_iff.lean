-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.kills_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:15:02.996079+00:00
-- url     : https://prove2.me/submissions/a8d305a5-b586-4094-a312-fac3e069f519

import Definitions.hex_e8.hex_18.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_GrothendieckTopDegree
import Definitions.hex_32.hex_23.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_PhiOnto
import Definitions.hex_4b.hex_28.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_LiftExistsSecondCase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial Formalism.CoboundaryTransfers
variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {B : Base ℤ_[ℓ] A} {M : ℕ}
  {D D' : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]
  [AddCommGroup D'] [Module A D'] [Module ℤ_[ℓ] D'] [IsScalarTower ℤ_[ℓ] A D']
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution {W : WachMod B M D} {W' : WachMod B M D'} (F : Hom W W') (u : ℤ_[ℓ]ˣ)
    (h : B.GammaX (u : ℤ_[ℓ])) (a : A) :
    (pairOfHom F u h).Kills a ↔ ∀ n ∈ W'.N, ∃ n₁ ∈ W.N, F.f n₁ = a • n := by
  constructor
  · intro hk n hn
    obtain ⟨x, hx, hfx⟩ := Submodule.mem_map.1 (hk n hn)
    exact ⟨x, hx, hfx⟩
  · intro h' n hn
    obtain ⟨x, hx, hfx⟩ := h' n hn
    exact Submodule.mem_map.2 ⟨x, hx, hfx⟩
end Formalism.RepresentationBoundsCohomology.N2
