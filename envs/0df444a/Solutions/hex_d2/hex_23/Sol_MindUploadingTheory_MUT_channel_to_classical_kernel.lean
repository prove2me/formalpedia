-- Prove2me | solution 1 for MindUploadingTheory.MUT_channel_to_classical_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T10:03:28.327289+00:00
-- url     : https://prove2.me/submissions/4c431bee-90d2-4d63-8c2e-ed7c6c8143c5

import Definitions.hex_6b.hex_b7.Def_MUT_QuantumClassicalClosure
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

open MindUploadingTheory
open scoped BigOperators Matrix

private theorem p2m_norm_entry (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [mul_comm]
  exact Complex.normSq_eq_conj_mul_self.symm

private theorem p2m_diag {I : Type} [Fintype I] [DecidableEq I]
    (N : WildeQIT.QChannel I I) (p : I → ℝ) (j : I) :
    N.apply (Matrix.diagonal fun i => (p i : ℂ)) j j =
      ((∑ i, p i * ∑ k, Complex.normSq (N.K k j i) : ℝ) : ℂ) := by
  have h (k : N.ι) :
      (N.K k * Matrix.diagonal (fun i => (p i : ℂ)) * (N.K k)ᴴ) j j =
        ∑ i, (N.K k j i * (p i : ℂ)) * star (N.K k j i) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp only [WildeQIT.QChannel.apply, Matrix.sum_apply, h, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← p2m_norm_entry]
  ac_rfl

private theorem p2m_kernel {I : Type} [Fintype I] [DecidableEq I]
    (N : WildeQIT.QChannel I I) (i j : I) :
    MUT_classicalKernel N i j = ∑ k, Complex.normSq (N.K k j i) := by
  have he : Matrix.single i i (1 : ℂ) =
      Matrix.diagonal (fun t => Complex.ofReal (if i = t then (1 : ℝ) else 0)) := by
    ext a b
    by_cases h : a = b
    · subst b
      by_cases hi : i = a <;> simp [Matrix.single_apply, hi]
    · rw [Matrix.diagonal_apply_ne' _ (Ne.symm h)]
      by_cases hi : i = a <;> simp_all [Matrix.single_apply]
  rw [MUT_classicalKernel, he, p2m_diag N (fun t => if i = t then 1 else 0), Complex.ofReal_re]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem solution {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (N : WildeQIT.QChannel I I) :
    (∀ i j, 0 ≤ MUT_classicalKernel N i j) ∧
    (∀ i, ∑ j, MUT_classicalKernel N i j = 1) ∧
    (∀ p : I → ℝ, MUT_dephase (N.apply (MUT_diagonalLaw p)) =
      MUT_diagonalLaw (MUT_classicalStep N p)) := by
  constructor
  · intro i j
    rw [p2m_kernel]
    exact Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  constructor
  · intro i
    simp_rw [p2m_kernel]
    have h := congrArg (fun A : Matrix I I ℂ => (A i i).re) N.complete
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Complex.one_re] at h
    simp_rw [mul_comm (star _), p2m_norm_entry, ← Complex.ofReal_sum, Complex.ofReal_re] at h
    rwa [Finset.sum_comm]
  · intro p
    unfold MUT_dephase MUT_diagonalLaw
    congr 1
    funext j
    rw [p2m_diag]
    simp only [MUT_classicalStep, p2m_kernel]
