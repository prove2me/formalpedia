-- Prove2me | solution 2 for SandpileSharpHessianExt.cylindrical_W1_sharpness_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:15:37.255065+00:00
-- url     : https://prove2.me/submissions/1560e97b-44ad-4418-897f-9dcef3a60a5e

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_0c.hex_da.Thm_SandpileSharpHessianExt_discLapD_cylindrical_eq_discLap2D
import Theorems.hex_75.hex_a4.Thm_SandpileSharpHessianExt_int_abs_le_one_of_sq_le_one
import Theorems.hex_d8.hex_e3.Thm_SandpileSharpHessianExt_int_abs_le_two_of_sq_le_four
import Theorems.hex_e0.hex_8a.Thm_SandpileSharpHessianExt_int_sq_nonneg

open SandpileSharpHessianExt

theorem solution
    {d : Nat} (i j : Fin d) (hij : i ≠ j) :
    let fW1 : Int × Int → Int := fun p => gW1 p.1 p.2
    let g_d : (Fin d → Int) → Int := cylLift i j fW1
    (g_d (zeroVec d) = 0) ∧
    (∀ x : Fin d → Int, x i * x i + x j * x j ≤ 1 → discLapD g_d x ≤ 0) ∧
    (∀ x : Fin d → Int, x i * x i + x j * x j ≤ 4 →
      -4 * x i * x i - 10 * x i * x j - 4 * x j * x j ≤ 16 * g_d x) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x hx
    rw [discLapD_cylindrical_eq_discLap2D i j hij]
    have hxi : -1 ≤ x i ∧ x i ≤ 1 := int_abs_le_one_of_sq_le_one (by have := int_sq_nonneg (x j); omega)
    have hxj : -1 ≤ x j ∧ x j ≤ 1 := int_abs_le_one_of_sq_le_one (by have := int_sq_nonneg (x i); omega)
    rcases (by omega : x i = -1 ∨ x i = 0 ∨ x i = 1) with hi | hi | hi <;>
    rcases (by omega : x j = -1 ∨ x j = 0 ∨ x j = 1) with hj | hj | hj <;>
    rw [hi, hj] at hx ⊢ <;> (try omega) <;> decide
  · intro x hx
    unfold cylLift
    have hxi : -2 ≤ x i ∧ x i ≤ 2 := int_abs_le_two_of_sq_le_four (by have := int_sq_nonneg (x j); omega)
    have hxj : -2 ≤ x j ∧ x j ≤ 2 := int_abs_le_two_of_sq_le_four (by have := int_sq_nonneg (x i); omega)
    rcases (by omega : x i = -2 ∨ x i = -1 ∨ x i = 0 ∨ x i = 1 ∨ x i = 2) with hi | hi | hi | hi | hi <;>
    rcases (by omega : x j = -2 ∨ x j = -1 ∨ x j = 0 ∨ x j = 1 ∨ x j = 2) with hj | hj | hj | hj | hj <;>
    rw [hi, hj] at hx ⊢ <;> (try omega) <;> decide
