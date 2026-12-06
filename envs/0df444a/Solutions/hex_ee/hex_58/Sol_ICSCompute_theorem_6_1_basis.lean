-- Prove2me | solution 1 for ICSCompute.theorem_6_1_basis
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:56:08.013391+00:00
-- url     : https://prove2.me/submissions/a232fa73-4eda-48e1-aed7-8c930066ac37

import Mathlib
import Definitions.hex_33.hex_0e.Def_ICSCompute_IsUSOOutmap
import Definitions.hex_2f.hex_b6.Def_ICSCompute_Tmat

namespace ICSCompute

namespace T61Proof

open QAlgorithms

open scoped InnerProductSpace

theorem bvec_apply {n : ℕ} (U : Fin n → Bool → Matrix Bool Bool ℂ) (h : Qubits n → Qubits n)
    (x y : Qubits n) : bvec U h x y = star (∏ i, U i (h x i) (x i) (y i)) := by
  simp [bvec, Matrix.mulVec, dotProduct, Pi.single_apply, Ux, piTensor, Matrix.conjTranspose_apply]

/-- The Gram entries `⟨b_{x'}, b_x⟩` (up to conjugation). -/
theorem gram {n : ℕ} (h : Qubits n → Qubits n) (hh : Eq62 h)
    (U : Fin n → Bool → Matrix Bool Bool ℂ) (hU : ∀ i a, U i a ∈ Matrix.unitaryGroup Bool ℂ)
    (x x' : Qubits n) :
    ∑ y : Qubits n, (∏ i, U i (h x i) (x i) (y i)) * star (∏ i, U i (h x' i) (x' i) (y i)) =
      if x = x' then 1 else 0 := by
  have e1 : ∀ y : Qubits n, (∏ i, U i (h x i) (x i) (y i)) * star (∏ i, U i (h x' i) (x' i) (y i)) =
      ∏ i, (U i (h x i) (x i) (y i) * star (U i (h x' i) (x' i) (y i))) := by
    intro y
    rw [Finset.prod_mul_distrib, star_prod]
  simp_rw [e1]
  have e2 := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i c => U i (h x i) (x i) c * star (U i (h x' i) (x' i) c))).symm
  rw [Fintype.piFinset_univ] at e2
  rw [e2]
  have e3 : ∀ i, ∑ c ∈ (Finset.univ : Finset Bool), U i (h x i) (x i) c * star (U i (h x' i) (x' i) c) =
      (U i (h x i) * star (U i (h x' i))) (x i) (x' i) := by
    intro i
    simp [Matrix.mul_apply, Matrix.star_apply]
  simp_rw [e3]
  split_ifs with hx
  · subst hx
    apply Finset.prod_eq_one
    intro i _
    rw [Matrix.mem_unitaryGroup_iff.mp (hU i _)]
    simp
  · obtain ⟨i, hi1, hi2⟩ := hh x x' hx
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hi2, Matrix.mem_unitaryGroup_iff.mp (hU i _)]
    simp [Matrix.one_apply, hi1]

theorem theorem_6_1_basis {n : ℕ} (h : Qubits n → Qubits n) (hh : Eq62 h)
    (U : Fin n → Bool → Matrix Bool Bool ℂ) (hU : ∀ i a, U i a ∈ Matrix.unitaryGroup Bool ℂ) :
    Orthonormal ℂ (fun x : Qubits n => (WithLp.toLp 2 (bvec U h x) : EuclideanSpace ℂ (Qubits n))) ∧
      Submodule.span ℂ
          (Set.range fun x : Qubits n => (WithLp.toLp 2 (bvec U h x) : EuclideanSpace ℂ (Qubits n))) =
        ⊤ ∧
      Tmat U h = ∑ x : Qubits n, Matrix.vecMulVec (Pi.single x 1) (Matrix.vecMul (Pi.single x 1) (Ux U h x)) ∧
      Tmat U h ∈ Matrix.unitaryGroup (Qubits n) ℂ 
 := by
  have hinner : ∀ x x' : Qubits n,
      ⟪(WithLp.toLp 2 (bvec U h x) : EuclideanSpace ℂ (Qubits n)), WithLp.toLp 2 (bvec U h x')⟫_ℂ =
        if x = x' then 1 else 0 := by
    intro x x'
    rw [← gram h hh U hU x x']
    simp only [PiLp.inner_apply, bvec_apply, RCLike.inner_apply, star_star]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp [mul_comm]
  have hon : Orthonormal ℂ
      (fun x : Qubits n => (WithLp.toLp 2 (bvec U h x) : EuclideanSpace ℂ (Qubits n))) :=
    orthonormal_iff_ite.mpr hinner
  have hstar : ∀ x, star (bvec U h x) = Matrix.vecMul (Pi.single x 1) (Ux U h x) := by
    intro x
    funext y
    rw [Pi.star_apply, bvec_apply, star_star]
    simp [Matrix.vecMul, dotProduct, Pi.single_apply, Ux, piTensor]
  have hT : Tmat U h = ∑ x : Qubits n,
      Matrix.vecMulVec (Pi.single x 1) (Matrix.vecMul (Pi.single x 1) (Ux U h x)) := by
    unfold Tmat
    simp_rw [hstar]
  refine ⟨hon, ?_, hT, ?_⟩
  · exact hon.linearIndependent.span_eq_top_of_card_eq_finrank (by rw [finrank_euclideanSpace])
  · rw [Matrix.mem_unitaryGroup_iff]
    have hTe : ∀ a b, Tmat U h a b = ∏ i, U i (h a i) (a i) (b i) := by
      intro a b
      rw [hT]
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.vecMul, dotProduct,
        Ux, piTensor]
    ext a a'
    rw [Matrix.mul_apply]
    simp only [Matrix.star_apply, hTe, RCLike.star_def]
    rw [show (1 : Matrix (Qubits n) (Qubits n) ℂ) a a' = if a = a' then 1 else 0 from
      Matrix.one_apply]
    rw [← gram h hh U hU a a']
    rfl

end T61Proof

end ICSCompute

open ICSCompute QAlgorithms in
theorem solution {n : ℕ} (h : Qubits n → Qubits n) (hh : Eq62 h)
    (U : Fin n → Bool → Matrix Bool Bool ℂ) (hU : ∀ i a, U i a ∈ Matrix.unitaryGroup Bool ℂ) :
    Orthonormal ℂ (fun x : Qubits n => (WithLp.toLp 2 (bvec U h x) : EuclideanSpace ℂ (Qubits n))) ∧
      Submodule.span ℂ
          (Set.range fun x : Qubits n => (WithLp.toLp 2 (bvec U h x) : EuclideanSpace ℂ (Qubits n))) =
        ⊤ ∧
      Tmat U h = ∑ x : Qubits n, Matrix.vecMulVec (Pi.single x 1) (Matrix.vecMul (Pi.single x 1) (Ux U h x)) ∧
      Tmat U h ∈ Matrix.unitaryGroup (Qubits n) ℂ 
:=
  T61Proof.theorem_6_1_basis h hh U hU

#print axioms solution
