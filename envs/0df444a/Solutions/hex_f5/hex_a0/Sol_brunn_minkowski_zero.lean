-- Prove2me | solution 1 for brunn_minkowski_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:39.822358+00:00
-- url     : https://prove2.me/submissions/550e0c21-9a50-4b4d-a4cf-faa76431a194

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
import Definitions.hex_24.hex_a2.Def_Isoperimetric_BrunnMinkowski

set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise
theorem _root_.solution
    {d : ℕ} {A B C : Set (Fin (d + 1) → ℝ)}
    (hA_zero : volume A = 0) (hA_nonempty : A.Nonempty) (hABC : A + B ⊆ C)
    : (volume A)^((d:ℝ)+1)⁻¹ + (volume B)^((d:ℝ)+1)⁻¹ ≤ (volume C)^((d:ℝ)+1)⁻¹ := by
  have h_zero_pow : (0 : ENNReal) ^ ((d : ℝ) + 1)⁻¹ = 0 :=
    ENNReal.zero_rpow_of_pos Nat.inv_pos_of_nat
  simp [hA_zero, h_zero_pow]
  gcongr 1
  calc
    volume B = volume ({hA_nonempty.some} + B) := by simp
    _ ≤ volume (A + B) := by gcongr; exact singleton_subset_iff.mpr hA_nonempty.some_mem
    _ ≤ volume C := by gcongr
