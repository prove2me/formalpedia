-- Prove2me | solution 1 for BesselTuranWronskianV3.bessel_series_termwise_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:17:38.629422+00:00
-- url     : https://prove2.me/submissions/4ffeaa5c-53d6-4a4d-86ba-e43113e4fc3b

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (k h : Nat) :
    ((k + 2) * fact (k + 1 + h) ≤ fact (k + 2 + h)) ∧
    (fact (k + 1) * fact (h + 1) ≤ fact (k + 1 + h)) := by
  constructor
  · have heq : k + 2 + h = (k + 1 + h) + 1 := by omega
    rw [heq, fact]
    exact Nat.mul_le_mul_right _ (by omega)
  · induction h with
    | zero =>
      have h1 : fact 1 = 1 := rfl
      rw [h1, Nat.mul_one, Nat.add_zero]
      exact Nat.le_refl _
    | succ j ih =>
      have h1 : k + 1 + (j + 1) = (k + 1 + j) + 1 := by omega
      have h2 : fact (j + 1 + 1) = (j + 2) * fact (j + 1) := rfl
      have h3 : fact (k + 1 + j + 1) = (k + 1 + j + 1) * fact (k + 1 + j) := rfl
      rw [h1, h3, h2, ← Nat.mul_assoc, Nat.mul_comm (fact (k + 1)) (j + 2), Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) ih
