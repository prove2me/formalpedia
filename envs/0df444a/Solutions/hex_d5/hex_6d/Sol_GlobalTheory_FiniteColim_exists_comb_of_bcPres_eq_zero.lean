-- Prove2me | solution 1 for GlobalTheory.FiniteColim.exists_comb_of_bcPres_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:54:39.259765+00:00
-- url     : https://prove2.me/submissions/fea97ccb-6d83-4123-aaea-708ca6a0e6cd

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
import Theorems.hex_c1.hex_9c.Thm_GlobalTheory_FiniteColim_bcPres_map
import Theorems.hex_9c.hex_34.Thm_GlobalTheory_TorsorColim_bcAct_tmul
import Theorems.hex_1b.hex_d3.Thm_GlobalTheory_TorsorColim_prodMapOf_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsorColim.bcAct_tmul
attribute [local simp] GlobalTheory.TorsorColim.prodMapOf_tmul



set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteColim
open MvPolynomial
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
namespace GlobalTheory.FiniteColim
theorem _root_.solution {n : ℕ} {L : Type} [Fintype L]
    (φ : MvPolynomial (Fin n) R →ₐ[R] A) (hφ : Function.Surjective φ)
    (rel : L → MvPolynomial (Fin n) R) (hker : RingHom.ker φ = Ideal.span (Set.range rel))
    (P : MvPolynomial (Fin n) S) (hP : bcPres (S := S) φ P = 0) :
    ∃ G : L → MvPolynomial (Fin n) S, ∑ l, G l * MvPolynomial.map (algebraMap R S) (rel l) = P := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R S
  let T := Algebra.TensorProduct.map (AlgHom.id R S) φ
  have hT : ∀ y, bcPres (S := S) φ (e y) = T y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s p =>
      simp only [e, T, MvPolynomial.algebraTensorAlgEquiv_tmul, map_smul, bcPres_map,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  have hmem : e.symm P ∈ RingHom.ker T := by
    rw [RingHom.mem_ker, ← hT, AlgEquiv.apply_symm_apply, hP]
  rw [Algebra.TensorProduct.lTensor_ker _ hφ, hker, Ideal.map_span] at hmem
  have hmem2 : P ∈ Ideal.span (Set.range (fun l => MvPolynomial.map (algebraMap R S) (rel l))) := by
    have := Ideal.mem_map_of_mem (e : S ⊗[R] MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) S) hmem
    rw [Ideal.map_span] at this
    convert this using 1
    · rw [Set.image_image, ← Set.range_comp]
      congr 2
      funext l
      simp [e, Algebra.TensorProduct.includeRight_apply, MvPolynomial.algebraTensorAlgEquiv_tmul]
    · simp
  exact Ideal.mem_span_range_iff_exists_fun.mp hmem2
end GlobalTheory.FiniteColim
