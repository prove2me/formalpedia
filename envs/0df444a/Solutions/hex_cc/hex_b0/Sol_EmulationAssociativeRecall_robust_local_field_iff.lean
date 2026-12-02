-- Prove2me | solution 1 for EmulationAssociativeRecall.robust_local_field_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:39:29.295149+00:00
-- url     : https://prove2.me/submissions/faebe03f-acf9-4d36-af88-3913322047f0

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

/-- Flipping the sign of the weights on `bad` gives the total weight minus twice the
weight on `bad`. -/
theorem robustLocalField_signedSum_eq {n : Nat} (bad : Finset (Fin n)) (w : Fin n → ℝ) :
    (∑ j, if j ∈ bad then -(w j) else w j) = (∑ j, w j) - 2 * ∑ j ∈ bad, w j := by
  have h : ∀ j, (if j ∈ bad then -(w j) else w j) =
      (w j - (if j ∈ bad then w j else 0)) - (if j ∈ bad then w j else 0) := by
    intro j
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_mem_eq]
  ring

/-- Termwise lower bound: if every `actual j` is within `error j` of `weight j`, the signed
local field is at least `∑ weight - 2 ∑_{bad} weight - ∑ error`. -/
theorem robustLocalField_signedSum_lower {n : Nat} (bad : Finset (Fin n))
    (w e a : Fin n → ℝ) (ha : ∀ j, |a j - w j| ≤ e j) :
    (∑ j, w j) - 2 * (∑ j ∈ bad, w j) - (∑ j, e j) ≤
      ∑ j, if j ∈ bad then -(a j) else a j := by
  rw [← robustLocalField_signedSum_eq bad w, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hj := abs_le.mp (ha j)
  split_ifs <;> linarith [hj.1, hj.2]

theorem solution (n r : Nat) (bias : ℝ) (weight error : Fin n → ℝ)
    (herr : ∀ j, 0 ≤ error j) :
    (∀ (bad : Finset (Fin n)) (actual : Fin n → ℝ), bad.card ≤ r →
      (∀ j, |actual j - weight j| ≤ error j) →
      0 < bias + ∑ j, if j ∈ bad then -(actual j) else actual j) ↔
    (∀ bad : Finset (Fin n), bad.card ≤ r →
      2 * (∑ j ∈ bad, weight j) + (∑ j, error j) < bias + ∑ j, weight j) := by
  constructor
  · intro h bad hcard
    -- Worst case: push every weight by its full error against the field.
    have hact : ∀ j, |(fun k => if k ∈ bad then weight k + error k else weight k - error k) j
        - weight j| ≤ error j := by
      intro j
      dsimp only
      split_ifs
      · rw [show weight j + error j - weight j = error j by ring, abs_of_nonneg (herr j)]
      · rw [show weight j - error j - weight j = -error j by ring, abs_neg,
          abs_of_nonneg (herr j)]
    have hpos := h bad _ hcard hact
    have hsum : (∑ j, if j ∈ bad then
          -((fun k => if k ∈ bad then weight k + error k else weight k - error k) j)
        else (fun k => if k ∈ bad then weight k + error k else weight k - error k) j) =
        (∑ j, weight j) - 2 * (∑ j ∈ bad, weight j) - (∑ j, error j) := by
      rw [← robustLocalField_signedSum_eq bad weight, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      split_ifs <;> ring
    rw [hsum] at hpos
    linarith
  · intro h bad actual hcard hact
    have h1 := robustLocalField_signedSum_lower bad weight error actual hact
    have h2 := h bad hcard
    linarith
