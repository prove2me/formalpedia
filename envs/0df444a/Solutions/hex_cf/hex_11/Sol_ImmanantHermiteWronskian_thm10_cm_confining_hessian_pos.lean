-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm10_cm_confining_hessian_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:34:39.823683+00:00
-- url     : https://prove2.me/submissions/4ae42993-5293-4c04-8856-89840f83d6cf

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (mi : Nat) (xi : Int) (hmi : 0 < mi) (hx : xi ≠ 0) :
    0 < (mi : Int) * (xi * xi) := by
  have hsq : 0 < xi * xi := by
    cases Int.lt_trichotomy xi 0 with
    | inl hneg =>
      have hpos : 0 < -xi := by omega
      have hmul : 0 < (-xi) * (-xi) := Int.mul_pos hpos hpos
      have heq : (-xi) * (-xi) = xi * xi := Int.neg_mul_neg xi xi
      rw [heq] at hmul
      exact hmul
    | inr hrest =>
      cases hrest with
      | inl hzero => exact absurd hzero hx
      | inr hpos => exact Int.mul_pos hpos hpos
  have hmiZ : (0 : Int) < (mi : Int) := by omega
  exact Int.mul_pos hmiZ hsq
