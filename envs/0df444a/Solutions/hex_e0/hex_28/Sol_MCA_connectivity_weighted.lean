-- Prove2me | solution 1 for MCA.connectivity_weighted
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:15:40.838811+00:00
-- url     : https://prove2.me/submissions/71287de0-4aa7-4e39-8d60-821203c103db

import Mathlib

open scoped BigOperators
open Matrix

theorem solution
    {n m : ℕ}
    (e v : Fin n → ℝ)
    (Fv : Matrix (Fin m) (Fin n) ℝ)
    (vS : Matrix (Fin n) (Fin m) ℝ)
    (ve : Matrix (Fin n) (Fin n) ℝ)
    (Se : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (veInv : Matrix (Fin n) (Fin n) ℝ)
    (fsInv : Matrix (Fin m) (Fin m) ℝ)
    (hfs_left : fsInv * (Fv * vS) = 1)
    (hfs_right : (Fv * vS) * fsInv = 1)
    (hve_left : veInv * ve = 1)
    (hve_right : ve * veInv = 1)
    (h_chain : (Fv * vS) * Se + Fv * ve = 0)
    (h_total : W = vS * Se + ve)
    (h_offdiag : ∀ i j, i ≠ j → ve i j = 0)
    (h_diag_scale : ∀ i, e i * ve i i = v i)
    (h_inv_entries : ∀ i, veInv i i = e i / v i) :
    (∀ i j, ∑ k, (e k / v k) * Se i k * vS k j = if i = j then -1 else 0) ∧
      (∀ i j, ∑ k, (e k / v k) * W i k * vS k j = 0) := by
  -- (ve * veInv) i j = ve i i * veInv i j, since ve is diagonal
  have hrow : ∀ i j, (ve * veInv) i j = ve i i * veInv i j := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk; rw [h_offdiag i k (Ne.symm hk), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hdiag : veInv = diagonal (fun k => e k / v k) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [h_inv_entries]
    · have h1 := hrow i i
      have h2 := hrow i j
      rw [hve_right] at h1 h2
      simp only [one_apply_eq] at h1
      simp only [one_apply_ne hij] at h2
      have hne : ve i i ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact one_ne_zero h1
      rw [diagonal_apply_ne _ hij]
      exact (mul_eq_zero.mp h2.symm).resolve_left hne
  have hSe : Se = -(fsInv * (Fv * ve)) := by
    have h := congrArg (fun X => fsInv * X) h_chain
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, hfs_left,
      Matrix.one_mul] at h
    rw [eq_neg_iff_add_eq_zero, ← Matrix.mul_assoc]; exact h
  have hkey : Se * veInv * vS = -1 := by
    rw [hSe, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc fsInv, Matrix.mul_assoc Fv,
      hve_right, Matrix.mul_one, Matrix.mul_assoc, hfs_left]
  have hW : W * veInv * vS = 0 := by
    rw [h_total, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc vS, Matrix.mul_assoc vS,
      hkey, hve_right, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one,
      neg_add_cancel]
  have hsum : ∀ {p : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) i j,
      ∑ k, (e k / v k) * A i k * vS k j = (A * veInv * vS) i j := by
    intro p A i j
    rw [hdiag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal]; ring
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [hsum, hkey, Matrix.neg_apply, one_apply]; split_ifs <;> simp
  · rw [hsum, hW, Matrix.zero_apply]
