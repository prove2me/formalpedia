-- Prove2me | solution 1 for TVLabelHiding.hidingLoss_eq_jointTV_sub_outputTV
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T10:51:52.976977+00:00
-- url     : https://prove2.me/submissions/c155adaa-4dd4-46dc-899b-ff5f8f11daaa

import Definitions.hex_c4.hex_26.Def_T69TVLabelHiding

open TVLabelHiding

variable {G X : Type*} [Fintype G] [Fintype X]

private theorem positive_sub_negative (z : ℝ) :
    positivePart z - negativePart z = z := by
  by_cases hz : z ≤ 0
  · simp [positivePart, negativePart, max_eq_right hz,
      max_eq_left (show 0 ≤ -z by linarith)]
  · have hz' : 0 ≤ z := le_of_not_ge hz
    simp [positivePart, negativePart,
      max_eq_left hz', max_eq_right (show -z ≤ 0 by linarith)]

private theorem positive_add_negative (z : ℝ) :
    positivePart z + negativePart z = |z| := by
  by_cases hz : z ≤ 0
  · rw [abs_of_nonpos hz]
    simp [positivePart, negativePart, max_eq_right hz,
      max_eq_left (show 0 ≤ -z by linarith)]
  · have hz' : 0 ≤ z := le_of_not_ge hz
    rw [abs_of_nonneg hz']
    simp [positivePart, negativePart,
      max_eq_left hz', max_eq_right (show -z ≤ 0 by linarith)]

private theorem min_eq_half_sub_abs {a b : ℝ} :
    min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with hab | hba
  · have hdiff : a - b ≤ 0 := by linarith
    rw [min_eq_left hab, abs_of_nonpos hdiff]
    ring
  · have hdiff : 0 ≤ a - b := by linarith
    rw [min_eq_right hba, abs_of_nonneg hdiff]
    ring

private theorem sum_positive_sub_negative (f : G → ℝ) :
    (∑ g : G, positivePart (f g)) - (∑ g : G, negativePart (f g)) =
      ∑ g : G, f g := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun g _ => positive_sub_negative (f g))

private theorem sum_positive_add_negative (f : G → ℝ) :
    (∑ g : G, positivePart (f g)) + (∑ g : G, negativePart (f g)) =
      ∑ g : G, |f g| := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun g _ => positive_add_negative (f g))

/-- Hiding a finite label loses exactly the positive/negative cancellation
mass, with the standard one-half normalization for total variation. -/
theorem solution
    (P Q : G → X → ℝ)
    (_hP : IsJointProbability P) (_hQ : IsJointProbability Q) :
    hidingLoss P Q = jointTV P Q - outputTV P Q := by
  have hpoint (x : X) :
      min (∑ g : G, positivePart (P g x - Q g x))
          (∑ g : G, negativePart (P g x - Q g x)) =
        ((∑ g : G, |P g x - Q g x|) -
          |∑ g : G, (P g x - Q g x)|) / 2 := by
    let f : G → ℝ := fun g => P g x - Q g x
    rw [← sum_positive_add_negative f, ← sum_positive_sub_negative f]
    exact min_eq_half_sub_abs
  unfold hidingLoss jointTV outputTV
  calc
    (∑ x : X,
      min (∑ g : G, positivePart (P g x - Q g x))
          (∑ g : G, negativePart (P g x - Q g x))) =
      ∑ x : X,
        ((∑ g : G, |P g x - Q g x|) -
          |∑ g : G, (P g x - Q g x)|) / 2 := by
            apply Finset.sum_congr rfl
            intro x _
            exact hpoint x
    _ = ((∑ x : X, ∑ g : G, |P g x - Q g x|) -
          ∑ x : X, |∑ g : G, (P g x - Q g x)|) / 2 := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
    _ = (∑ g : G, ∑ x : X, |P g x - Q g x|) / 2 -
          (∑ x : X, |∑ g : G, (P g x - Q g x)|) / 2 := by
            rw [Finset.sum_comm]
            ring

