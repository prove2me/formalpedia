-- Prove2me | solution 1 for SubspaceTheorem.norm_bound_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-11-27T10:59:57.723529+00:00
-- url     : https://prove2.me/submissions/aa1cda7d-c399-42b9-b668-398c1931fa88

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

private lemma natAbs_cast_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    rw [Int.natAbs_negSucc, Int.cast_negSucc, abs_of_neg (neg_lt_zero.mpr (by positivity))]
    push_cast
    ring

-- Target: SubspaceTheorem.norm_bound_mulVec (e97c099a-3be1-4ddc-8938-73d8882f9d1e)
theorem solution
    (n : ℕ) (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℤ) :
    ∀ i : Fin n,
      |M.mulVec (fun j => (x j : ℝ)) i| ≤
        (∑ j : Fin n, |M i j|) *
          ((Finset.univ.sup (fun j => (x j).natAbs) : ℕ) : ℝ) := by
  have _ := hn
  intro i
  simp only [Matrix.mulVec, dotProduct]
  have hbound : ∀ j : Fin n, |(x j : ℝ)| ≤
      ((Finset.univ.sup (fun k => (x k).natAbs) : ℕ) : ℝ) := by
    intro j
    rw [← natAbs_cast_real (x j)]
    exact_mod_cast Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ j)
  calc |∑ j : Fin n, M i j * (x j : ℝ)|
      ≤ ∑ j : Fin n, |M i j * (x j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |M i j| * |(x j : ℝ)| := by
        congr 1; ext j; exact abs_mul (M i j) (x j : ℝ)
    _ ≤ ∑ j : Fin n, |M i j| *
          ((Finset.univ.sup (fun k => (x k).natAbs) : ℕ) : ℝ) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbound j) (abs_nonneg _)
    _ = (∑ j : Fin n, |M i j|) *
          ((Finset.univ.sup (fun k => (x k).natAbs) : ℕ) : ℝ) := by
        rw [← Finset.sum_mul]
