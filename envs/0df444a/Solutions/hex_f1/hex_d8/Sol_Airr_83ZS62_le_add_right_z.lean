-- Prove2me | solution 1 for Airr_83ZS62.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:37:05.81165+00:00
-- url     : https://prove2.me/submissions/3d2747b2-1515-432d-a762-4218219ad108

theorem solution (a k : Nat) : a ≤ a + k := by
  induction k with
  | zero => exact Nat.le.refl
  | succ m ih => exact Nat.le.step ih
