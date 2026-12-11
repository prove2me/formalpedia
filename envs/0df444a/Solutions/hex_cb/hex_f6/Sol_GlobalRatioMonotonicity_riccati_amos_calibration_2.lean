-- Prove2me | solution 2 for GlobalRatioMonotonicity.riccati_amos_calibration
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:32:17.466614+00:00
-- url     : https://prove2.me/submissions/cab90b7d-94eb-406f-ba57-947644f6c3ac

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution {U a x : Rat} (hU : U ≠ 0) (hx : x ≠ 0)
    (hquad : x * U * U + 2 * a * U - x = 0) :
    U⁻¹ - U = 2 * a / x := by
  have h1 : x * U * (U⁻¹ - U) = x - x * U * U := by
    have hUi : U * U⁻¹ = 1 := Rat.mul_inv_cancel U hU
    calc
      x * U * (U⁻¹ - U) = x * (U * U⁻¹) - x * U * U := by grind
      _ = x * 1 - x * U * U := by rw [hUi]
      _ = x - x * U * U := by grind
  have h2 : x * U * (2 * a / x) = 2 * a * U := by
    have hxi : x * x⁻¹ = 1 := Rat.mul_inv_cancel x hx
    have hdiv : 2 * a / x = 2 * a * x⁻¹ := rfl
    rw [hdiv]
    calc
      x * U * (2 * a * x⁻¹) = (x * x⁻¹) * (2 * a * U) := by grind
      _ = 1 * (2 * a * U) := by rw [hxi]
      _ = 2 * a * U := by grind
  have hprod : x * U * (U⁻¹ - U) = x * U * (2 * a / x) := by
    rw [h1, h2]; grind
  have hxU : x * U ≠ 0 := by
    intro h0
    have hinv : x⁻¹ * (x * U) = 0 := by rw [h0, Rat.mul_zero]
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel x hx, Rat.one_mul] at hinv
    exact hU hinv
  have hL : (x * U)⁻¹ * ((x * U) * (U⁻¹ - U)) = U⁻¹ - U := by
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hxU, Rat.one_mul]
  have hR : (x * U)⁻¹ * ((x * U) * (2 * a / x)) = 2 * a / x := by
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hxU, Rat.one_mul]
  calc
    U⁻¹ - U = (x * U)⁻¹ * ((x * U) * (U⁻¹ - U)) := hL.symm
    _ = (x * U)⁻¹ * ((x * U) * (2 * a / x)) := by rw [hprod]
    _ = 2 * a / x := hR
