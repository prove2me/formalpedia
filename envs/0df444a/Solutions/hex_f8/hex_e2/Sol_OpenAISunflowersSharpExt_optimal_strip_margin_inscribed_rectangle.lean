-- Prove2me | solution 1 for OpenAISunflowersSharpExt.optimal_strip_margin_inscribed_rectangle
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:02:56.199815+00:00
-- url     : https://prove2.me/submissions/11c2f137-86c0-4a22-9fc3-cad20cc93a8c

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_c5.hex_bc.Thm_OpenAISunflowersSharpExt_mul_sq_eq
import Theorems.hex_26.hex_eb.Thm_OpenAISunflowersSharpExt_sq_eq_zero_int
import Theorems.hex_91.hex_9e.Thm_OpenAISunflowersSharpExt_sq_nonneg_int
import Theorems.hex_9c.hex_bc.Thm_OpenAISunflowersSharpExt_sq_sub_int

open OpenAISunflowersSharpExt

theorem solution (zn D : Int) :
    ((D * D) * (D * D) - 4 * (zn * zn) * (D * D - zn * zn)
      = (D * D - 2 * (zn * zn)) * (D * D - 2 * (zn * zn))) ∧
    (4 * (zn * zn) * (D * D - zn * zn) ≤ (D * D) * (D * D)) ∧
    (4 * (zn * zn) * (D * D - zn * zn) = (D * D) * (D * D) ↔ 2 * (zn * zn) = D * D) ∧
    (2 * zn = D → 4 * (4 * (zn * zn) * (D * D - zn * zn)) = 3 * ((D * D) * (D * D))) := by
  have hid : (D * D) * (D * D) - 4 * (zn * zn) * (D * D - zn * zn)
      = (D * D - 2 * (zn * zn)) * (D * D - 2 * (zn * zn)) := by
    rw [sq_sub_int (D * D) (2 * (zn * zn)), mul_sq_eq 2 (zn * zn), Int.mul_sub (4 * (zn * zn))]
    have a1 : 2 * (D * D * (2 * (zn * zn))) = 4 * (zn * zn) * (D * D) := by ac_rfl
    have a2 : (2 : Int) * 2 * ((zn * zn) * (zn * zn)) = 4 * (zn * zn) * (zn * zn) := by ac_rfl
    rw [a1, a2]; omega
  refine ⟨hid, ?_, ?_, ?_⟩
  · have hnn := sq_nonneg_int (D * D - 2 * (zn * zn))
    omega
  · constructor
    · intro heq
      have hz : (D * D - 2 * (zn * zn)) * (D * D - 2 * (zn * zn)) = 0 := by omega
      have h0 := sq_eq_zero_int (D * D - 2 * (zn * zn)) hz
      omega
    · intro h2
      have hz : (D * D - 2 * (zn * zn)) * (D * D - 2 * (zn * zn)) = 0 := by
        have hsub : D * D - 2 * (zn * zn) = 0 := by omega
        rw [hsub]; rfl
      omega
  · intro hD2
    have hDsq : D * D = 4 * (zn * zn) := by
      rw [← hD2, mul_sq_eq 2 zn]
      have h4 : (2 : Int) * 2 = 4 := rfl
      rw [h4]
    rw [hDsq]
    have hsub : 4 * (zn * zn) - zn * zn = 3 * (zn * zn) := by omega
    rw [hsub]
    ac_rfl
