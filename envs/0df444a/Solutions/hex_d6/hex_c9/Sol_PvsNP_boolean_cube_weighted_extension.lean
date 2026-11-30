-- Prove2me | solution 1 for PvsNP.boolean_cube_weighted_extension
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T03:09:54.558627+00:00
-- url     : https://prove2.me/submissions/5ca9e9f6-9e9e-417c-aaea-2609a6aee08a

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators

theorem solution {Index FieldValue : Type}
    [Fintype Index] [DecidableEq Index] [Field FieldValue]
    (label : (Index → Bool) → FieldValue) (weight : Index → FieldValue)
    (nonzero : ∀ i, 1 + weight i ≠ 0) :
    (∑ a : Index → Bool, label a * ∏ i, if a i then weight i else 1) =
      (∏ i, (1 + weight i)) * ∑ a : Index → Bool, label a *
        ∏ i, if a i then weight i / (1 + weight i) else 1 - weight i / (1 + weight i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> simp only [Bool.false_eq_true, if_false, if_true]
  · field_simp [nonzero i]
    ring
  · field_simp [nonzero i]

#print axioms solution
