-- Prove2me | solution 1 for GlobalTheory.HermEichler.eich_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:02:24.319799+00:00
-- url     : https://prove2.me/submissions/2b75d294-4fdd-4cac-8221-2ab137b0b16b

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
import Theorems.hex_25.hex_d4.Thm_GlobalTheory_HermEichler_eich_mulVec
import Theorems.hex_66.hex_e1.Thm_GlobalTheory_HermEichler_hf_add_left
import Theorems.hex_95.hex_31.Thm_GlobalTheory_HermEichler_hf_smul_left
import Theorems.hex_ae.hex_95.Thm_GlobalTheory_HermEichler_hf_sub_left
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_HermEichler_hf_add_right
import Theorems.hex_91.hex_11.Thm_GlobalTheory_HermEichler_hf_smul_right
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_HermEichler_hf_sub_right
import Theorems.hex_bf.hex_af.Thm_GlobalTheory_HermEichler_hf_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)
variable {c J}
namespace GlobalTheory.HermEichler
theorem _root_.solution (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j) {x : Fin n → R} {ι : Matrix (Fin n) (Fin m) R}
    (hxx : hf c J x x = 0) (hιx : ∀ z, hf c J (ι *ᵥ z) x = 0) (a₁ a₂ : R) (v₁ v₂ : Fin m → R) :
    eich c J x ι a₁ v₁ * eich c J x ι a₂ v₂ = eich c J x ι (a₁ + a₂ - hf c J (ι *ᵥ v₂) (ι *ᵥ v₁)) (v₁ + v₂) := by
  have hxι : ∀ z, hf c J x (ι *ᵥ z) = 0 := fun z => by rw [hf_herm c J hc hJ, hιx, map_zero]
  refine Matrix.ext_of_mulVec_single fun k => ?_
  rw [← Matrix.mulVec_mulVec]
  generalize (Pi.single k (1 : R) : Fin n → R) = t
  simp only [eich_mulVec, hf_add_left, hf_sub_left, hf_smul_left, hf_add_right, hf_sub_right, hf_smul_right, hxx, hιx, hxι,
    Matrix.mulVec_add, map_add, map_sub, hc]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring
end GlobalTheory.HermEichler
