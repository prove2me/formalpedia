-- Prove2me | solution 1 for NewtonLCP.corollary_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:15:57.487386+00:00
-- url     : https://prove2.me/submissions/7951011c-8d1a-44d2-9075-ad9a9bbb1cb7

import Mathlib
import Definitions.hex_c8.hex_36.Def_NewtonLCP_MatrixClasses

set_option autoImplicit false
open Matrix Polynomial NewtonLCP

private theorem p0_det_one_add_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι ℝ) (hN : IsP0 N) : 0 < (1 + N).det := by
  classical
  let p : Polynomial ℝ := (1 + (Polynomial.X : Polynomial ℝ) • N.map Polynomial.C).det
  have hcoeff (k : ℕ) : 0 ≤ p.coeff k := by
    dsimp [p]
    rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    exact Finset.sum_nonneg (fun S _ => hN S)
  have hc0 : p.coeff 0 = 1 := by
    dsimp [p]
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_det_add_X_smul,
      Matrix.det_one, Polynomial.eval_one]
  have heval : p.eval 1 = (1 + N).det := by
    change (Polynomial.evalRingHom (1 : ℝ))
      (1 + (Polynomial.X : Polynomial ℝ) • N.map Polynomial.C).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;>
      simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, h]
  have hpos : 1 ≤ p.eval 1 := by
    calc
      1 = p.coeff 0 := hc0.symm
      _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k :=
        Finset.single_le_sum (fun k _ => hcoeff k) (Finset.mem_range.mpr (by omega))
      _ = p.eval 1 := by
        rw [Polynomial.eval_eq_sum_range]
        simp
  rw [heval] at hpos
  linarith

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : IsP0 M) (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    (1 + diagonal d * M * diagonal d).det ≠ 0 := by
  classical
  let N : Matrix ι ι ℝ := diagonal d * M * diagonal d
  have hN : IsP0 N := by
    intro S
    have hsub : N.submatrix (fun i : S => (i : ι)) (fun i : S => (i : ι)) =
        diagonal (fun i : S => d i) *
          M.submatrix (fun i : S => (i : ι)) (fun i : S => (i : ι)) *
          diagonal (fun i : S => d i) := by
      ext i j
      simp [N, Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hsub]
    simp only [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_nonneg (mul_nonneg
      (Finset.prod_nonneg (fun i _ => (hd i).le)) (hM S))
      (Finset.prod_nonneg (fun i _ => (hd i).le))
  exact ne_of_gt (p0_det_one_add_pos N hN)
