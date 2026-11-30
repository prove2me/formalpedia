-- Prove2me | solution 1 for GlobalTheory.FiniteColim.bcPres_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:55:14.859873+00:00
-- url     : https://prove2.me/submissions/082b7999-6860-41e1-8f3d-0a51d4f9a74f

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
import Theorems.hex_c1.hex_9c.Thm_GlobalTheory_FiniteColim_bcPres_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteColim
open MvPolynomial
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
namespace GlobalTheory.FiniteColim
theorem _root_.solution {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] A)
    (hφ : Function.Surjective φ) : Function.Surjective (bcPres (S := S) φ) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul s a =>
    obtain ⟨P, rfl⟩ := hφ a
    refine ⟨s • MvPolynomial.map (algebraMap R S) P, ?_⟩
    rw [map_smul, bcPres_map, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, map_add _ _ _⟩
end GlobalTheory.FiniteColim
