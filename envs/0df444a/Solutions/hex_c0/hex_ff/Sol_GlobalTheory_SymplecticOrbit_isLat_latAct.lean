-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.isLat_latAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:08:28.370973+00:00
-- url     : https://prove2.me/submissions/cf9af712-d55f-4118-9f3d-3a08af362e86

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}
namespace GlobalTheory.SymplecticOrbit
theorem _root_.solution (γ : Sp g) {M : Submodule ℤ (Fl g)} (hM : IsLat M) : IsLat (latAct M γ) := by
  obtain ⟨hd, hz⟩ := hM
  have h1 : (γ⁻¹).mat * γ.mat = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have h2 : γ.mat * (γ⁻¹).mat = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  let e : Fl g ≃ₗ[ℝ] Fl g := LinearEquiv.ofLinear (vecMulLinear γ.mat) (vecMulLinear (γ⁻¹).mat)
    (LinearMap.ext fun x => by simp [h1]) (LinearMap.ext fun x => by simp [h2])
  have : latAct M γ = ZLattice.comap ℝ M e.toContinuousLinearEquiv.toLinearMap := by
    ext x
    simp only [latAct, ZLattice.comap, Submodule.mem_map, Submodule.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [e, h1] using hy
    · intro hx
      exact ⟨_, hx, by simp [e, h2]⟩
  rw [this]
  exact ⟨inferInstance, inferInstance⟩
end GlobalTheory.SymplecticOrbit
