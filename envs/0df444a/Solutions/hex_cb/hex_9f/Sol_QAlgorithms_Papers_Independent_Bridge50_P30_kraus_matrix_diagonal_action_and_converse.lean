-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P30.kraus_matrix_diagonal_action_and_converse
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:38:37.331274+00:00
-- url     : https://prove2.me/submissions/42d5deda-bd74-4191-84ac-d5a6c120c7f6

import Definitions.hex_2f.hex_99.Def_QAlgorithms_Papers_Independent_Bridge50_P30

noncomputable section

open scoped BigOperators Matrix ComplexOrder

open QAlgorithms
open QAlgorithms.Papers.Independent.Bridge50.P30
open QAlgorithms.Papers.Independent.Information100.P50
  (M Lin choiMatrix hilbertSchmidtAdjoint)
open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

namespace P30KrausAux

/-- The classical channel attached to a matrix `T`. -/
def classMap {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) : Lin N N where
  toFun X := Matrix.diagonal (fun i => ∑ j, (T i j : ℂ) * X j j)
  map_add' X Y := by
    ext a b; simp [Matrix.diagonal_apply, mul_add, Finset.sum_add_distrib]; split_ifs <;> simp
  map_smul' c X := by
    ext a b
    simp [Matrix.diagonal_apply, Finset.mul_sum]
    split_ifs
    · refine Finset.sum_congr rfl fun _ _ => by ring
    · simp

lemma classMap_apply {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (X : M N) :
    classMap T X = Matrix.diagonal (fun i => ∑ j, (T i j : ℂ) * X j j) := rfl

def krausOp {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (k : Fin (N * N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((Real.sqrt (T (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) : ℝ) : ℂ) •
    Matrix.single (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 1

lemma sum_reindex {N : ℕ} {β : Type*} [AddCommMonoid β] (f : Fin N × Fin N → β) :
    ∑ k : Fin (N * N), f (finProdFinEquiv.symm k) = ∑ i, ∑ j, f (i, j) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm f, Fintype.sum_prod_type]

lemma sqrt_sq_c {x : ℝ} (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

lemma diag_lin {N : ℕ} (Phi : Lin N N) (ρ : Matrix (Fin N) (Fin N) ℂ)
    (h : ρ = Matrix.diagonal (fun j => ρ j j)) (i : Fin N) :
    Phi ρ i i = ∑ j, ρ j j * Phi (Matrix.single j j 1) i i := by
  have hs : ρ = ∑ j, ρ j j • Matrix.single j j (1 : ℂ) := by
    conv_lhs => rw [h]
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hab : a = b
    · subst hab; simp
    · have hn : ∀ x : Fin N, ¬(x = a ∧ x = b) := fun x h => hab (h.1.symm.trans h.2)
      simp [hab, hn]
  conv_lhs => rw [hs]
  rw [map_sum]
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

end P30KrausAux

open P30KrausAux in
theorem solution
    {N : ℕ} (hN : 0 < N) :
    (∀ (Phi : Lin N N) (rho : M N),
      IsBistochastic Phi → IsDensityMatrix rho →
      rho = Matrix.diagonal (fun j => rho j j) →
      let p : Fin N → ℝ := fun j => (rho j j).re
      let q : Fin N → ℝ := fun j => (Phi rho j j).re
      p ∈ stdSimplex ℝ (Fin N) ∧ q ∈ stdSimplex ℝ (Fin N) ∧
        q = (krausMatrix Phi).mulVec p) ∧
    (∀ (p q : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ),
      p ∈ stdSimplex ℝ (Fin N) → q ∈ stdSimplex ℝ (Fin N) →
      T ∈ doublyStochastic ℝ (Fin N) → q = T.mulVec p →
      ∃ Phi : Lin N N, IsBistochastic Phi ∧ T = krausMatrix Phi ∧
        Matrix.diagonal (fun j => (q j : ℂ)) =
          Phi (Matrix.diagonal (fun j => (p j : ℂ)))) := by
  refine ⟨?_, ?_⟩
  · intro Phi rho hPhi hrho hdiag p q
    obtain ⟨⟨m, E, hK, hE⟩, _⟩ := hPhi
    have hpsd : (Phi rho).PosSemidef := by
      rw [hE, krausApply]
      exact Matrix.posSemidef_sum _ fun k _ => hrho.1.mul_mul_conjTranspose_same (E k)
    have htr : (Phi rho).trace = 1 := by
      rw [hE, krausApply, Matrix.trace_sum]
      have : ∀ k, (E k * rho * (E k)ᴴ).trace = ((E k)ᴴ * E k * rho).trace := by
        intro k; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simp_rw [this, ← Matrix.trace_sum, ← Finset.sum_mul]
      rw [show (∑ k, (E k)ᴴ * E k) = 1 from hK, Matrix.one_mul, hrho.2]
    have hreal : ∀ j, rho j j = ((rho j j).re : ℂ) := by
      intro j
      have h := hrho.1.diag_nonneg (i := j)
      exact (Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 h).2.symm))
    refine ⟨⟨fun j => (Complex.nonneg_iff.1 (hrho.1.diag_nonneg (i := j))).1, ?_⟩,
      ⟨fun j => (Complex.nonneg_iff.1 (hpsd.diag_nonneg (i := j))).1, ?_⟩, ?_⟩
    · have := congrArg Complex.re hrho.2
      simpa [Matrix.trace, p] using this
    · have := congrArg Complex.re htr
      simpa [Matrix.trace, q] using this
    · funext i
      simp only [q, p, krausMatrix, Matrix.mulVec, dotProduct]
      rw [diag_lin Phi rho hdiag i, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hreal j]
      simp [Complex.mul_re]
      ring
  · intro p q T hp hq hT hqT
    refine ⟨classMap T, ⟨⟨N * N, krausOp T, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · -- Kraus normalization
      unfold IsKrausFamily krausOp
      rw [sum_reindex (fun ij : Fin N × Fin N =>
        (((Real.sqrt (T ij.1 ij.2) : ℝ) : ℂ) • Matrix.single ij.1 ij.2 (1 : ℂ))ᴴ *
          (((Real.sqrt (T ij.1 ij.2) : ℝ) : ℂ) • Matrix.single ij.1 ij.2 (1 : ℂ)))]
      ext a b
      simp only [Matrix.sum_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_single,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.single_mul_single_same, Matrix.smul_apply,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal, star_one, mul_one]
      simp only [← mul_assoc, sqrt_sq_c (nonneg_of_mem_doublyStochastic hT),
        Matrix.single_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_comm]
        simp
        rw [← Complex.ofReal_sum]
        simp [sum_col_of_mem_doublyStochastic hT]
      · have hn : ∀ x : Fin N, ¬(x = a ∧ x = b) := fun x h => hab (h.1.symm.trans h.2)
        simp [hab, hn]
    · intro X
      unfold krausApply krausOp
      rw [sum_reindex (fun ij : Fin N × Fin N =>
        (((Real.sqrt (T ij.1 ij.2) : ℝ) : ℂ) • Matrix.single ij.1 ij.2 (1 : ℂ)) * X *
          (((Real.sqrt (T ij.1 ij.2) : ℝ) : ℂ) • Matrix.single ij.1 ij.2 (1 : ℂ))ᴴ)]
      rw [classMap_apply]
      ext a b
      simp only [Matrix.sum_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_single,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Complex.star_def,
        Complex.conj_ofReal, star_one]
      simp only [Matrix.single_mul_mul_single, Matrix.single_apply, Matrix.diagonal_apply,
        one_mul, mul_one]
      by_cases hab : a = b
      · subst hab
        simp only [if_true, and_self]
        simp [← mul_assoc, sqrt_sq_c (nonneg_of_mem_doublyStochastic hT)]
      · have hn : ∀ x : Fin N, ¬(x = a ∧ x = b) := fun x h => hab (h.1.symm.trans h.2)
        simp [hab, hn]
    · rw [classMap_apply]
      ext a b
      simp [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      · rw [← Complex.ofReal_sum, sum_row_of_mem_doublyStochastic hT]; simp
      · rfl
    · ext i j
      simp [krausMatrix, classMap_apply, Matrix.single_apply]
    · rw [classMap_apply, hqT]
      congr 1
      funext i
      simp [Matrix.mulVec, dotProduct]
