-- Prove2me | solution 1 for QCloneFan.no_signaling
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:36:14.317378+00:00
-- url     : https://prove2.me/submissions/dfe9ee87-ed70-4f62-ae74-6a3cd85d5ca7

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

open Matrix

theorem solution {a a' b b' : Type} [Fintype a] [DecidableEq a] [Fintype a']
    [Fintype b] [DecidableEq b] [Fintype b']
    (A : Matrix a a ℂ →ₗ[ℂ] Matrix a' a' ℂ) (hA : ∀ X, (A X).trace = X.trace)
    (B : Matrix b b ℂ →ₗ[ℂ] Matrix b' b' ℂ) (ρ : Matrix (a × b) (a × b) ℂ) :
    QAlgorithms.traceLeft (QFairEx.kronMap A B ρ) = B (QAlgorithms.traceLeft ρ) := by
  have hTL : ∀ (X : Matrix a' a' ℂ) (Y : Matrix b' b' ℂ),
      QAlgorithms.traceLeft (Matrix.kroneckerMap (· * ·) X Y) = X.trace • Y := by
    intro X Y
    ext k l
    simp [QAlgorithms.traceLeft, Matrix.trace, Matrix.diag, Finset.sum_mul]
  have hlin : ∀ (M N : Matrix (a' × b') (a' × b') ℂ) (c : ℂ),
      QAlgorithms.traceLeft (M + N) = QAlgorithms.traceLeft M + QAlgorithms.traceLeft N ∧
      QAlgorithms.traceLeft (c • M) = c • QAlgorithms.traceLeft M := by
    intro M N c
    constructor <;> ext k l <;> simp [QAlgorithms.traceLeft, Finset.sum_add_distrib, Finset.mul_sum]
  let T : Matrix (a' × b') (a' × b') ℂ →ₗ[ℂ] Matrix b' b' ℂ :=
    { toFun := QAlgorithms.traceLeft
      map_add' := fun M N => (hlin M N 0).1
      map_smul' := fun c M => (hlin M M c).2 }
  have hT : ∀ M, QAlgorithms.traceLeft M = T M := fun _ => rfl
  have hρ : QAlgorithms.traceLeft ρ =
      ∑ k : b, ∑ l : b, (∑ i : a, ρ (i, k) (i, l)) • Matrix.single k l (1 : ℂ) := by
    ext x y
    simp only [QAlgorithms.traceLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_and]
    simp [Finset.sum_ite_eq']
  have htr : ∀ i j : a, (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
    intro i j
    split_ifs with h
    · subst h; exact Matrix.trace_single_eq_same _ _
    · exact Matrix.trace_single_eq_of_ne _ _ _ h
  rw [hρ, map_sum]
  simp_rw [map_sum, map_smul]
  rw [hT, QFairEx.kronMap, map_sum]
  simp_rw [map_sum, map_smul, ← hT, hTL, hA, htr, ite_smul, one_smul, zero_smul]
  simp_rw [smul_ite, smul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
