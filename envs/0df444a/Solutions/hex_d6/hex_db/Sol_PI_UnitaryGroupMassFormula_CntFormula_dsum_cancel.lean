-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.dsum_cancel
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:46:19.118827+00:00
-- url     : https://prove2.me/submissions/ca848789-fb02-40df-930a-6679e721cdbd

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

set_option autoImplicit false

theorem solution {K : Type} [CommRing K] {r : ℕ} (S : Matrix (Fin r) (Fin r) K) (X Y : Fin r → K) :
    ∑ a, (∑ a', S a a' * X a') * Y a + ∑ a, (∑ a', -S a' a * Y a') * X a = 0 := by
  have h1 : (∑ a, (∑ a', S a a' * X a') * Y a)
      = ∑ a, ∑ a', S a a' * X a' * Y a := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_mul]
  have h2 : (∑ a, (∑ a', -S a' a * Y a') * X a)
      = - ∑ a, ∑ a', S a' a * Y a' * X a := by
    calc
      (∑ a, (∑ a', -S a' a * Y a') * X a)
          = ∑ a, ∑ a', (-S a' a * Y a') * X a := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.sum_mul]
      _ = ∑ a, ∑ a', -(S a' a * Y a' * X a) := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro a' ha'
            ring
      _ = - ∑ a, ∑ a', S a' a * Y a' * X a := by
            simp_rw [Finset.sum_neg_distrib]
  have h3 : (∑ a, ∑ a', S a' a * Y a' * X a)
      = ∑ a, ∑ a', S a a' * X a' * Y a := by
    calc
      (∑ a, ∑ a', S a' a * Y a' * X a)
          = ∑ a', ∑ a, S a' a * Y a' * X a := by
            exact Finset.sum_comm
      _ = ∑ a, ∑ a', S a a' * X a' * Y a := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro a' ha'
            ring
  rw [h1, h2, h3]
  simp
