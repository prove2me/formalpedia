-- Prove2me | solution 1 for MindUpload.JointReadoutBudget.exactEnergyForTwoEqualReadoutShifts
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:59:58.540323+00:00
-- url     : https://prove2.me/submissions/9b38ae35-027e-489e-aa15-612e51890a2a

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem solution
    (r s m E : ℝ) (hunit : r^2+s^2=1) (hr : -1 < r) (hm : 0 ≤ m) :
    (∃ x y : ℝ, m ≤ x ∧ m ≤ r*x+s*y ∧ x^2+y^2 ≤ E) ↔
      2*m^2 ≤ (1+r)*E := by
  have hr1 : 0 < 1 + r := by linarith
  constructor
  · rintro ⟨x, y, hx, hxy, hE⟩
    have h2m : 2*m ≤ (1+r)*x + s*y := by linarith
    have hcs : ((1+r)*x + s*y)^2 ≤ (2+2*r)*(x^2+y^2) := by
      nlinarith [sq_nonneg ((1+r)*y - s*x)]
    have h4 : (2*m)^2 ≤ ((1+r)*x + s*y)^2 := by
      have h0 : 0 ≤ 2*m := by linarith
      nlinarith [mul_le_mul h2m h2m h0 (le_trans h0 h2m)]
    nlinarith [mul_le_mul_of_nonneg_left hE hr1.le]
  · intro h
    have hne : (1 + r) ≠ 0 := ne_of_gt hr1
    refine ⟨m, m*s/(1+r), le_refl _, ?_, ?_⟩
    · have hy : (1+r)*(m*s/(1+r)) = m*s := by field_simp
      have key : (1+r)*(r*m + s*(m*s/(1+r))) = (1+r)*m := by
        have : (1+r)*(r*m + s*(m*s/(1+r))) = r*m*(1+r) + s*((1+r)*(m*s/(1+r))) := by ring
        rw [this, hy]; nlinarith
      nlinarith
    · have hy : (1+r)*(m*s/(1+r)) = m*s := by field_simp
      have key : (1+r)^2*(m^2 + (m*s/(1+r))^2) = 2*m^2*(1+r) := by
        have : (1+r)^2*(m^2 + (m*s/(1+r))^2) = (1+r)^2*m^2 + ((1+r)*(m*s/(1+r)))^2 := by ring
        rw [this, hy]; nlinarith
      have hpos : 0 < (1+r)^2 := by nlinarith
      by_contra hc
      push_neg at hc
      nlinarith [mul_lt_mul_of_pos_left hc hpos]


#print axioms solution
