-- Prove2me | solution 1 for PvsNP.acceptance_weighted_log_density
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T23:06:44.104045+00:00
-- url     : https://prove2.me/submissions/e35c5333-fce3-4773-94b7-822c555a78d7

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution {Seed : Type*} (seeds : Finset Seed)
    (weight keep accept : Seed → ℝ)
    (nonnegWeight : ∀ i ∈ seeds, 0 ≤ weight i)
    (nonnegAccept : ∀ i ∈ seeds, 0 ≤ accept i)
    (keepRange : ∀ i ∈ seeds, 0 ≤ keep i ∧ keep i ≤ 1)
    (positiveAccept : ∀ i ∈ seeds, 0 < keep i → 0 < accept i)
    (massPos : 0 < ∑ i ∈ seeds, weight i * keep i)
    (densityPos : 0 < ∑ i ∈ seeds, weight i * accept i) :
    let mass := ∑ i ∈ seeds, weight i * keep i
    let density := ∑ i ∈ seeds, weight i * accept i
    mass * (-Real.log (density / mass)) ≤
      ∑ i ∈ seeds, (weight i * keep i) * (-Real.log (accept i)) := by
  dsimp only
  let mass := ∑ i ∈ seeds, weight i * keep i
  let density := ∑ i ∈ seeds, weight i * accept i
  let center := density / mass
  have centerPos : 0 < center := div_pos densityPos massPos
  have centerMass : mass * center = density := by
    dsimp only [center]
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt massPos)]
  have bounded : (∑ i ∈ seeds, (weight i * keep i) * accept i) ≤ density := by
    apply Finset.sum_le_sum
    intro i inside
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (nonnegAccept i inside) (keepRange i inside).2)
      (nonnegWeight i inside)
  have quotientBound : (∑ i ∈ seeds, (weight i * keep i) * accept i) / center ≤ mass :=
    (div_le_iff₀ centerPos).mpr (centerMass ▸ bounded)
  have pointwise (i : Seed) (inside : i ∈ seeds) :
      (weight i * keep i) * ((-Real.log center + 1) - accept i / center) ≤
        (weight i * keep i) * (-Real.log (accept i)) := by
    by_cases absent : keep i = 0
    · simp [absent]
    have acceptPos := positiveAccept i inside
      (lt_of_le_of_ne (keepRange i inside).1 (Ne.symm absent))
    have tangent := Real.log_le_sub_one_of_pos (div_pos acceptPos centerPos)
    rw [Real.log_div (ne_of_gt acceptPos) (ne_of_gt centerPos)] at tangent
    exact mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg (nonnegWeight i inside) (keepRange i inside).1)
  have expand : (∑ i ∈ seeds, (weight i * keep i) * ((-Real.log center + 1) - accept i / center)) =
      mass * (-Real.log center + 1) - (∑ i ∈ seeds, (weight i * keep i) * accept i) / center := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass]
    congr 1
    simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
  change mass * (-Real.log center) ≤ _
  calc
    _ ≤ ∑ i ∈ seeds, (weight i * keep i) * ((-Real.log center + 1) - accept i / center) := by
      rw [expand, mul_add, mul_one]
      linarith
    _ ≤ _ := Finset.sum_le_sum pointwise
