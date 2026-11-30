-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.isSymm_moeb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:33:56.382974+00:00
-- url     : https://prove2.me/submissions/1dc29506-71e9-4e20-9a1a-721a442c8115

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
import Theorems.hex_88.hex_0b.Thm_GlobalTheory_SymplecticOrbit_cmat_symp
import Theorems.hex_3b.hex_1f.Thm_GlobalTheory_SymplecticOrbit_cmat_mul_fromRows_inv
import Theorems.hex_e7.hex_9c.Thm_GlobalTheory_SymplecticOrbit_fromRows_J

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
theorem _root_.solution (γ : Sp g) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) :
    (moeb γ τ).IsSymm := by
  have h := fromRows_J (moeb γ τ)
  rw [← cmat_mul_fromRows_inv γ hτ, transpose_mul, transpose_mul] at h
  have h2 : (den γ τ)⁻¹ᵀ * ((fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ))ᵀ * (cmat γ)ᵀ) *
      J (Fin g) ℂ * (cmat γ * fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ) * (den γ τ)⁻¹) =
      (den γ τ)⁻¹ᵀ * ((fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ))ᵀ *
        ((cmat γ)ᵀ * J (Fin g) ℂ * cmat γ) * fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ)) *
        (den γ τ)⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [h2, cmat_symp, fromRows_J, hτ.isSymm.eq] at h
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul] at h
  exact (sub_eq_zero.1 h.symm).symm
end GlobalTheory.SymplecticOrbit
