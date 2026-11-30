-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertLargestMarkExponentialBound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:27:37.160725+00:00
-- url     : https://prove2.me/submissions/8993a8ac-4eed-469e-a012-7846a272d526

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

set_option autoImplicit false

theorem solution (n : Nat) (z : Fin n → Real) (y : Real)
    (hz : ∀ i, 0 < z i) (hy : 0 ≤ y) :
    (if y < ∑ i, z i then (1 : Real) else 0) ≤
      ∑ i : Fin n, Real.exp (((∑ j : Fin n, min (z i) (z j)) - y) / z i) := by
  classical
  by_cases h : y < ∑ i : Fin n, z i
  · rw [if_pos h]
    have hn : 0 < n := by
      cases n with
      | zero =>
          simp at h
          linarith
      | succ m => exact Nat.succ_pos m
    obtain ⟨i, _, hmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin n)) z
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hzi : ∀ j : Fin n, z j ≤ z i := by
      intro j
      exact hmax j (Finset.mem_univ j)
    have hsum : (∑ j : Fin n, min (z i) (z j)) = ∑ j : Fin n, z j := by
      apply Finset.sum_congr rfl
      intro j _
      exact min_eq_right (hzi j)
    have harg : 0 ≤ ((∑ j : Fin n, min (z i) (z j)) - y) / z i := by
      rw [hsum]
      exact div_nonneg (by linarith) (le_of_lt (hz i))
    have hterm : 1 ≤ Real.exp (((∑ j : Fin n, min (z i) (z j)) - y) / z i) := by
      simpa using Real.exp_le_exp.mpr harg
    refine le_trans hterm ?_
    simpa using
      (Finset.single_le_sum
        (fun j _ => le_of_lt (Real.exp_pos
          (((∑ k : Fin n, min (z j) (z k)) - y) / z j)))
        (Finset.mem_univ i))
  · rw [if_neg h]
    simpa using
      (Finset.sum_nonneg
        (fun i _ => le_of_lt (Real.exp_pos
          (((∑ j : Fin n, min (z i) (z j)) - y) / z i))))
