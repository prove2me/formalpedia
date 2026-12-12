-- Prove2me | solution 1 for FiniteFreeRootGaps.deformed_cubic_discriminant_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:15:03.100843+00:00
-- url     : https://prove2.me/submissions/2f88bc4f-7be6-4cfe-8ec8-50d488f69ccc

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution (mu ut vt : Int) :
    let U := mu * ut
    let V := mu * vt
    (U * U) * (V * V) + mu * (mu + 3) * (U * V) - (mu + 1) * (U * U * U + V * V * V) - mu * mu * mu =
    (mu * mu * mu) * (mu * ((ut * ut - vt) * (vt * vt - ut)) - (ut * ut * ut + vt * vt * vt + 1 - 3 * (ut * vt))) := by
  simp only
  have hfac : (ut * ut - vt) * (vt * vt - ut) =
              ut * ut * (vt * vt) - ut * ut * ut - vt * vt * vt + ut * vt := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e2 : vt * (vt * vt) = vt * vt * vt := by ac_rfl
    have e3 : vt * ut = ut * vt := Int.mul_comm vt ut
    rw [e2, e3]; omega
  rw [hfac]
  have t1 : (mu * ut * (mu * ut)) * (mu * vt * (mu * vt)) =
            (mu * mu * mu) * (mu * (ut * ut * (vt * vt))) := by ac_rfl
  have t2 : mu * (mu + 3) * (mu * ut * (mu * vt)) =
            (mu * mu * mu) * (mu * (ut * vt)) + (mu * mu * mu) * (3 * (ut * vt)) := by
    rw [Int.mul_add, Int.add_mul]
    have e1 : mu * mu * (mu * ut * (mu * vt)) = (mu * mu * mu) * (mu * (ut * vt)) := by ac_rfl
    have e2 : mu * 3 * (mu * ut * (mu * vt)) = (mu * mu * mu) * (3 * (ut * vt)) := by ac_rfl
    rw [e1, e2]
  have t3 : (mu + 1) * (mu * ut * (mu * ut) * (mu * ut) + mu * vt * (mu * vt) * (mu * vt)) =
            (mu * mu * mu) * (mu * (ut * ut * ut)) + (mu * mu * mu) * (mu * (vt * vt * vt)) +
            (mu * mu * mu) * (ut * ut * ut) + (mu * mu * mu) * (vt * vt * vt) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]
    have e1 : mu * (mu * ut * (mu * ut) * (mu * ut)) = (mu * mu * mu) * (mu * (ut * ut * ut)) := by ac_rfl
    have e2 : mu * (mu * vt * (mu * vt) * (mu * vt)) = (mu * mu * mu) * (mu * (vt * vt * vt)) := by ac_rfl
    have e3 : mu * ut * (mu * ut) * (mu * ut) = (mu * mu * mu) * (ut * ut * ut) := by ac_rfl
    have e4 : mu * vt * (mu * vt) * (mu * vt) = (mu * mu * mu) * (vt * vt * vt) := by ac_rfl
    rw [e1, e2, e3, e4]; omega
  rw [t1, t2, t3]
  have hr : (mu * mu * mu) * (mu * (ut * ut * (vt * vt) - ut * ut * ut - vt * vt * vt + ut * vt) -
                              (ut * ut * ut + vt * vt * vt + 1 - 3 * (ut * vt))) =
            (mu * mu * mu) * (mu * (ut * ut * (vt * vt))) -
            (mu * mu * mu) * (mu * (ut * ut * ut)) -
            (mu * mu * mu) * (mu * (vt * vt * vt)) +
            (mu * mu * mu) * (mu * (ut * vt)) -
            (mu * mu * mu) * (ut * ut * ut) -
            (mu * mu * mu) * (vt * vt * vt) -
            (mu * mu * mu) +
            (mu * mu * mu) * (3 * (ut * vt)) := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
    omega
  rw [hr]; omega
