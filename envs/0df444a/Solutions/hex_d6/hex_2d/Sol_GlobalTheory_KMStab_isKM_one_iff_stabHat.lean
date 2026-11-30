-- Prove2me | solution 1 for GlobalTheory.KMStab.isKM_one_iff_stabHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:21:06.243921+00:00
-- url     : https://prove2.me/submissions/6408e826-d4ae-4d57-a413-37b0eb4b9599

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHat
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_KMStab_mem_hat_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
open GlobalTheory GlobalTheory.KMStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.KMStab
theorem _root_.solution (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E))
    (k : Matrix (Fin n) (Fin n) (RA F E)) (hk : IsUA c G k) :
    IsKM c G L 1 k ↔ GlobalTheory.Mem.Vol.StabHat F L k := by
  have hdet : IsUnit k.det := hk.1
  constructor
  · rintro ⟨-, h2, h3⟩ y
    rw [← mem_hat_iff, ← mem_hat_iff]
    constructor
    · intro hy
      obtain ⟨z, hz, hzk⟩ := h2 y hy
      have : k *ᵥ y = z + y := by rw [one_smul] at hzk; rw [← hzk]; abel
      rw [this]; exact add_mem hz hy
    · intro hy
      obtain ⟨z, hz, hzk⟩ := h3 _ hy
      have hinj : z = y := by
        have e1 : k⁻¹ *ᵥ (k *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        have e2 : k⁻¹ *ᵥ (k *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        rw [← e1, ← e2, hzk]
      rw [← hinj]; exact hz
  · intro hS
    refine ⟨hk, fun x hx => ?_, fun x hx => ?_⟩
    · have hkx : k *ᵥ x ∈ hat F L := (mem_hat_iff L _).2 ((hS x).1 ((mem_hat_iff L x).1 hx))
      exact ⟨k *ᵥ x - x, sub_mem hkx hx, by rw [one_smul]⟩
    · have e : k *ᵥ (k⁻¹ *ᵥ x) = x := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      refine ⟨k⁻¹ *ᵥ x, (mem_hat_iff L _).2 ((hS _).2 ?_), e⟩
      rw [e]; exact (mem_hat_iff L x).1 hx
end GlobalTheory.KMStab
