-- Prove2me | solution 1 for HsVirial.hardSphereLens_radial_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:52.920288+00:00
-- url     : https://prove2.me/submissions/073bb480-d771-4453-a30e-7183c20fa0e0

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Theorems.hex_7a.hex_1d.Thm_HsVirial_intervalIntegral_hardSphereLens_mul_sq
import Theorems.hex_bd.hex_88.Thm_HsVirial_hardSphereKappa_eq


set_option autoImplicit true
open HsVirial
open Set
open MeasureTheory
open intervalIntegral
open scoped Interval
noncomputable section
namespace HsVirial
theorem _root_.solution :
    4 * Real.pi *
        (∫ s in (0 : ℝ)..1,
          (hardSphereKappa - hardSphereLens s) * s ^ 2) =
      17 * Real.pi ^ 2 / 18 := by
  have hlens : IntervalIntegrable
      (fun s : ℝ => hardSphereLens s * s ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold hardSphereLens
    fun_prop
  calc
    4 * Real.pi *
        (∫ s in (0 : ℝ)..1,
          (hardSphereKappa - hardSphereLens s) * s ^ 2) =
      4 * Real.pi *
        (hardSphereKappa * (∫ s in (0 : ℝ)..1, s ^ 2) -
          ∫ s in (0 : ℝ)..1, hardSphereLens s * s ^ 2) := by
      congr 2
      have hpow : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 1 :=
        intervalIntegrable_pow 2
      have hsub := intervalIntegral.integral_sub
        (hpow.const_mul hardSphereKappa) hlens
      have hpoint :
          (fun s : ℝ => (hardSphereKappa - hardSphereLens s) * s ^ 2) =
            (fun s : ℝ => hardSphereKappa * s ^ 2 -
              hardSphereLens s * s ^ 2) := by
        funext s
        ring
      rw [hpoint, hsub, intervalIntegral.integral_const_mul]
    _ = 4 * Real.pi *
        (hardSphereKappa * (1 / 3 : ℝ) - 5 * Real.pi / 24) := by
      rw [integral_pow, intervalIntegral_hardSphereLens_mul_sq]
      norm_num
    _ = 17 * Real.pi ^ 2 / 18 := by
      rw [hardSphereKappa_eq]
      ring
end HsVirial
