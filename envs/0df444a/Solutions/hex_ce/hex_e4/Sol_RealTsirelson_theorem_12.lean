-- Prove2me | solution 1 for RealTsirelson.theorem_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:08:06.532067+00:00
-- url     : https://prove2.me/submissions/f5cb8ef4-bbba-43c8-95e6-c3e005ac74f1

import Mathlib
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_df.hex_33.Def_RealTsirelson_CorrelationSets
import Theorems.hex_8d.hex_42.Thm_RealTsirelson_eq_81_85
import Theorems.hex_d9.hex_94.Thm_RealTsirelson_theorem_7

open scoped Kronecker Matrix ComplexOrder

open RealTsirelson
namespace P8

open Matrix

lemma trace_reindex {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) (M : Matrix m m ℝ) :
    (M.submatrix e.symm e.symm).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

lemma sum_kron_one {α n m : Type*} [Fintype α] [Fintype n] [DecidableEq m]
    (E : α → Matrix n n ℝ) : ∑ a, (E a ⊗ₖ (1 : Matrix m m ℝ)) = (∑ a, E a) ⊗ₖ (1 : Matrix m m ℝ) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

lemma sum_one_kron {α n m : Type*} [Fintype α] [Fintype n] [DecidableEq m]
    (F : α → Matrix n n ℝ) : ∑ a, ((1 : Matrix m m ℝ) ⊗ₖ F a) = (1 : Matrix m m ℝ) ⊗ₖ (∑ a, F a) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

lemma sum_submatrix {α m n : Type*} [Fintype α] (e : m → n) (M : α → Matrix n n ℝ) :
    ∑ a, (M a).submatrix e e = (∑ a, M a).submatrix e e := by
  ext i j
  simp [Matrix.sum_apply]

/-- real tensor-product behaviours are real commuting behaviours -/
lemma tensorR_sub_commR (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    CTensorR X Y A B ⊆ CCommR X Y A B := by
  rintro p ⟨dA, dB, ρ, E, F, hρ, hE, hF, hp⟩
  let e : Fin dA × Fin dB ≃ Fin (dA * dB) := finProdFinEquiv
  refine ⟨dA * dB, ρ.submatrix e.symm e.symm,
    fun x a => (E x a ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℝ)).submatrix e.symm e.symm,
    fun y b => ((1 : Matrix (Fin dA) (Fin dA) ℝ) ⊗ₖ F y b).submatrix e.symm e.symm,
    ⟨hρ.1.submatrix _, by rw [trace_reindex]; exact hρ.2⟩, fun x => ⟨fun a => ?_, ?_⟩,
    fun y => ⟨fun b => ?_, ?_⟩, fun x y a b => ?_, fun x y a b => ?_⟩
  · exact ((hE x).1 a).kronecker Matrix.PosSemidef.one |>.submatrix _
  · rw [sum_submatrix, sum_kron_one, (hE x).2, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  · exact (Matrix.PosSemidef.one.kronecker ((hF y).1 b)).submatrix _
  · rw [sum_submatrix, sum_one_kron, (hF y).2, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  · show _ * _ = _ * _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  · rw [hp, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, trace_reindex]

/-- complexification of a real positive semidefinite matrix -/
lemma psd_complexify {n : Type*} [Fintype n] (M : Matrix n n ℝ) (hM : M.PosSemidef) :
    (M.map (fun r : ℝ => (r : ℂ))).PosSemidef := by
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    have := congrFun (congrFun hM.1.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym]
  · have hu := hM.dotProduct_mulVec_nonneg (fun i => (x i).re)
    have hv := hM.dotProduct_mulVec_nonneg (fun i => (x i).im)
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial] at hu hv
    rw [Complex.le_def]
    simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, Complex.zero_re, Complex.zero_im,
      Complex.re_sum, Complex.im_sum]
    constructor
    · have e : ∀ i, (star (x i) * ∑ j, (M i j : ℂ) * x j).re =
          (x i).re * ∑ j, M i j * (x j).re + (x i).im * ∑ j, M i j * (x j).im := by
        intro i
        simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.re_sum, Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          add_zero]
        ring
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib]
      linarith
    · have e : ∀ i, (star (x i) * ∑ j, (M i j : ℂ) * x j).im =
          (x i).re * ∑ j, M i j * (x j).im - (x i).im * ∑ j, M i j * (x j).re := by
        intro i
        simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.re_sum, Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          add_zero]
        ring
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib]
      have hswap : ∑ i, (x i).im * ∑ j, M i j * (x j).re = ∑ i, (x i).re * ∑ j, M i j * (x j).im := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [hsym j i]; ring
      rw [hswap, sub_self]

/-- real commuting behaviours are complex commuting behaviours -/
lemma commR_sub_commC (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    CCommR X Y A B ⊆ CCommC X Y A B := by
  rintro p ⟨d, σ, E, F, hσ, hE, hF, hcomm, hp⟩
  let c : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℂ := fun M => M.map (fun r : ℝ => (r : ℂ))
  have hc_mul : ∀ M N : Matrix (Fin d) (Fin d) ℝ, c (M * N) = c M * c N := fun M N =>
    (Matrix.map_mul (f := Complex.ofRealHom))
  have hc_one : c 1 = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [c]
    · simp [c, h]
  have hc_tr : ∀ M : Matrix (Fin d) (Fin d) ℝ, (c M).trace = (M.trace : ℂ) := by
    intro M
    simp [c, Matrix.trace]
  refine ⟨d, c σ, fun x a => c (E x a), fun y b => c (F y b), ⟨psd_complexify _ hσ.1, ?_⟩,
    fun x => ⟨fun a => psd_complexify _ ((hE x).1 a), ?_⟩,
    fun y => ⟨fun b => psd_complexify _ ((hF y).1 b), ?_⟩, fun x y a b => ?_, fun x y a b => ?_⟩
  · rw [hc_tr, hσ.2]; simp
  · show ∑ a, c (E x a) = 1
    rw [show ∑ a, c (E x a) = c (∑ a, E x a) by ext i j; simp [c, Matrix.sum_apply], (hE x).2, hc_one]
  · show ∑ b, c (F y b) = 1
    rw [show ∑ b, c (F y b) = c (∑ b, F y b) by ext i j; simp [c, Matrix.sum_apply], (hF y).2, hc_one]
  · show c (E x a) * c (F y b) = c (F y b) * c (E x a)
    rw [← hc_mul, ← hc_mul, (hcomm x y a b).eq]
  · rw [hp, ← hc_mul, ← hc_mul, hc_tr]
    simp

end P8

open P8 in
/-- **Theorem 12** (arXiv:2610.06767v1, p. 22). For all finite sets of settings `X, Y` and
outcomes `A, B`, with Hilbert-space dimension finite but unbounded, the five notions of separated
measurements give the same behaviours:
`C^fin_R-tensor,ℝ = C^fin_tensor,ℝ = C^fin_commuting,ℝ = C^fin_tensor = C^fin_commuting` (Eq. (109)). -/
theorem solution (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    CRTensorR X Y A B = CTensorR X Y A B ∧ CTensorR X Y A B = CCommR X Y A B ∧
      CCommR X Y A B = CTensorC X Y A B ∧ CTensorC X Y A B = CCommC X Y A B := by
  obtain ⟨h1, h2⟩ := RealTsirelson.eq_81_85 X Y A B
  have h3 := RealTsirelson.theorem_7 X Y A B
  have hP : CTensorR X Y A B = CCommR X Y A B := by
    refine Set.Subset.antisymm (tensorR_sub_commR X Y A B) ?_
    intro p hp
    have := commR_sub_commC X Y A B hp
    rw [← h3, h2] at this
    exact this
  exact ⟨h1.symm.trans h2, hP, hP.symm.trans h2.symm, h3⟩
