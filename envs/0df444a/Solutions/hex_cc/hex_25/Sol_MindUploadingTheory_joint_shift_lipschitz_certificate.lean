-- Prove2me | solution 1 for MindUploadingTheory.joint_shift_lipschitz_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T02:08:30.422707+00:00
-- url     : https://prove2.me/submissions/aa901df6-af34-4489-85b1-b33194bc1f2d

import Definitions.hex_c8.hex_45.Def_MUT_JointEnvironmentShift
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MindUploadingTheory
open scoped BigOperators

set_option linter.unusedVariables false in
theorem solution
    {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]
    (p q loss : X → ℝ) (hp : IsFiniteLaw p)
    (rho L nominal beta : ℝ) (hrho : 0 ≤ rho) (hL : 0 ≤ L)
    (hloss : ∀ x y, |loss x - loss y| ≤ L * dist x y)
    (hnominal : (∑ x, p x * loss x) ≤ nominal + beta)
    (hshift : FiniteJointShift p q rho) :
    (∑ x, q x * loss x) ≤ nominal + beta + L * rho := by
  obtain ⟨_, g, ⟨hg, hrow, hcost⟩, hgq⟩ := hshift
  have hpoint (x y : X) : loss y ≤ loss x + L * dist x y := by
    have h := (le_abs_self (loss y - loss x)).trans (hloss y x)
    rw [dist_comm y x] at h
    linarith
  have hsum (x : X) : (∑ y, g x y * (loss x + L * dist x y)) =
      p x * loss x + L * ∑ y, g x y * dist x y := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hrow x, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    ring
  calc
    _ = ∑ y, ∑ x, g x y * loss y := by
      rw [← hgq]
      simp only [shiftPlanOutput, Finset.sum_mul]
    _ = ∑ x, ∑ y, g x y * loss y := Finset.sum_comm
    _ ≤ ∑ x, ∑ y, g x y * (loss x + L * dist x y) := by
      apply Finset.sum_le_sum
      intro x _
      exact Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hpoint x y) (hg x y))
    _ = (∑ x, p x * loss x) + L*(∑ x, ∑ y, g x y * dist x y) := by
      simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := add_le_add hnominal (mul_le_mul_of_nonneg_left hcost hL)
