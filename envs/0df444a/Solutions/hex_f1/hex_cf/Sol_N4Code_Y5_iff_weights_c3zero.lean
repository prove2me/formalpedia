-- Prove2me | solution 1 for N4Code.Y5_iff_weights_c3zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:24.053425+00:00
-- url     : https://prove2.me/submissions/bf3028de-87d2-48a1-8da6-f5549500c774

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_50.hex_af.Thm_N4Code_Y5_iff_col1
import Theorems.hex_b2.hex_c8.Thm_N4Code_dRow0_of_type1356
import Theorems.hex_1b.hex_0b.Thm_N4Code_dRow1_of_type1356
import Theorems.hex_53.hex_a0.Thm_N4Code_dRow2_of_type1356
import Theorems.hex_68.hex_87.Thm_N4Code_dRow3_of_type1356
import Theorems.hex_9c.hex_52.Thm_N4Code_w_i_eq_zero_of_count_zero
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0) :
    Y5 C t y ↔ y t = true ∧
      w_i C 1 y + w_i C 5 y + (count C 6 - w_i C 6 y) =
        (count C 1 - w_i C 1 y) + (count C 5 - w_i C 5 y) + w_i C 6 y + 1 ∧
      count C 6 + 1 ≤ 2 * w_i C 6 y ∧
      2 * w_i C 5 y + 1 ≤ count C 5 := by
  have hw3 : w_i C 3 y = 0 := w_i_eq_zero_of_count_zero C 3 y h3
  have hw1le : w_i C 1 y ≤ count C 1 := w_i_le_count C 1 y
  have hw5le : w_i C 5 y ≤ count C 5 := w_i_le_count C 5 y
  have hw6le : w_i C 6 y ≤ count C 6 := w_i_le_count C 6 y
  have hd0 : dRow C 0 y = w_i C 1 y + w_i C 5 y + w_i C 6 y := by
    rw [dRow0_of_type1356 C htypes y, hw3]
    simp
  have hd1 : dRow C 1 y = w_i C 1 y + (count C 5 - w_i C 5 y) + (count C 6 - w_i C 6 y) := by
    rw [dRow1_of_type1356 C htypes y, hw3]
    simp
  have hd2' : dRow C 2 y = w_i C 1 y + w_i C 5 y + (count C 6 - w_i C 6 y) := by
    rw [dRow2_of_type1356 C htypes y, hw3, h3]
    simp
  have hd3 : dRow C 3 y = (count C 1 - w_i C 1 y) + (count C 5 - w_i C 5 y) + w_i C 6 y := by
    rw [dRow3_of_type1356 C htypes y, hw3, h3]
    simp
  rw [Y5_iff_col1 C t y hcol]
  constructor
  · intro h
    rcases h with ⟨hyt, hmin, hd2⟩
    have hd0ge : dRow C 3 y + 2 ≤ dRow C 0 y := (le_min_iff.mp hmin).1
    have hd1ge : dRow C 3 y + 2 ≤ dRow C 1 y := (le_min_iff.mp hmin).2
    have hcond1 : w_i C 1 y + w_i C 5 y + (count C 6 - w_i C 6 y) =
        (count C 1 - w_i C 1 y) + (count C 5 - w_i C 5 y) + w_i C 6 y + 1 := by
      rw [hd2', hd3] at hd2
      exact hd2
    have hcond2 : count C 6 + 1 ≤ 2 * w_i C 6 y := by
      have hd0ge' : w_i C 1 y + w_i C 5 y + w_i C 6 y ≥
          (count C 1 - w_i C 1 y) + (count C 5 - w_i C 5 y) + w_i C 6 y + 2 := by
        have h := hd0ge
        rw [hd3, hd0] at h
        exact h
      have hz1 : (w_i C 1 y : ℤ) + (w_i C 5 y : ℤ) + ((count C 6 - w_i C 6 y) : ℤ) =
          ((count C 1 - w_i C 1 y) : ℤ) + ((count C 5 - w_i C 5 y) : ℤ) + (w_i C 6 y : ℤ) + 1 := by
        exact_mod_cast hcond1
      have hd0geZ : (w_i C 1 y : ℤ) + (w_i C 5 y : ℤ) + (w_i C 6 y : ℤ) ≥
          ((count C 1 : ℤ) - w_i C 1 y) + ((count C 5 : ℤ) - w_i C 5 y) + (w_i C 6 y : ℤ) + 2 := by
        exact_mod_cast hd0ge'
      have hcond2' : (count C 6 : ℤ) + 1 ≤ 2 * (w_i C 6 y : ℤ) := by omega
      exact_mod_cast hcond2'
    have hcond3 : 2 * w_i C 5 y + 1 ≤ count C 5 := by
      have hd1ge' : w_i C 1 y + (count C 5 - w_i C 5 y) + (count C 6 - w_i C 6 y) ≥
          (count C 1 - w_i C 1 y) + (count C 5 - w_i C 5 y) + w_i C 6 y + 2 := by
        have h := hd1ge
        rw [hd3, hd1] at h
        exact h
      have hz1 : (w_i C 1 y : ℤ) + (w_i C 5 y : ℤ) + ((count C 6 - w_i C 6 y) : ℤ) =
          ((count C 1 - w_i C 1 y) : ℤ) + ((count C 5 - w_i C 5 y) : ℤ) + (w_i C 6 y : ℤ) + 1 := by
        exact_mod_cast hcond1
      have hd1geZ : (w_i C 1 y : ℤ) + ((count C 5 : ℤ) - w_i C 5 y) + ((count C 6 : ℤ) - w_i C 6 y) ≥
          ((count C 1 : ℤ) - w_i C 1 y) + ((count C 5 : ℤ) - w_i C 5 y) + (w_i C 6 y : ℤ) + 2 := by
        exact_mod_cast hd1ge'
      have hcond3' : 2 * (w_i C 5 y : ℤ) + 1 ≤ (count C 5 : ℤ) := by omega
      exact_mod_cast hcond3'
    exact ⟨hyt, hcond1, hcond2, hcond3⟩
  · intro h
    rcases h with ⟨hyt, hcond1, hcond2, hcond3⟩
    refine ⟨hyt, ?_, ?_⟩
    · have hge0 : dRow C 3 y + 2 ≤ dRow C 0 y := by
        rw [hd3, hd0]
        have hz1 : (w_i C 1 y : ℤ) + (w_i C 5 y : ℤ) + ((count C 6 : ℤ) - w_i C 6 y) =
            ((count C 1 : ℤ) - w_i C 1 y) + ((count C 5 : ℤ) - w_i C 5 y) + (w_i C 6 y : ℤ) + 1 := by
          exact_mod_cast hcond1
        have hc2 : (count C 6 : ℤ) + 1 ≤ 2 * (w_i C 6 y : ℤ) := by
          exact_mod_cast hcond2
        have hgeZ : (w_i C 1 y : ℤ) + (w_i C 5 y : ℤ) + (w_i C 6 y : ℤ) ≥
            ((count C 1 : ℤ) - w_i C 1 y) + ((count C 5 : ℤ) - w_i C 5 y) + (w_i C 6 y : ℤ) + 2 := by omega
        exact_mod_cast hgeZ
      have hge1 : dRow C 3 y + 2 ≤ dRow C 1 y := by
        rw [hd3, hd1]
        have hz1 : (w_i C 1 y : ℤ) + (w_i C 5 y : ℤ) + ((count C 6 : ℤ) - w_i C 6 y) =
            ((count C 1 : ℤ) - w_i C 1 y) + ((count C 5 : ℤ) - w_i C 5 y) + (w_i C 6 y : ℤ) + 1 := by
          exact_mod_cast hcond1
        have hc3 : 2 * (w_i C 5 y : ℤ) + 1 ≤ (count C 5 : ℤ) := by
          exact_mod_cast hcond3
        have hgeZ : (w_i C 1 y : ℤ) + ((count C 5 : ℤ) - w_i C 5 y) + ((count C 6 : ℤ) - w_i C 6 y) ≥
            ((count C 1 : ℤ) - w_i C 1 y) + ((count C 5 : ℤ) - w_i C 5 y) + (w_i C 6 y : ℤ) + 2 := by omega
        exact_mod_cast hgeZ
      exact le_min hge0 hge1
    · rw [hd2', hd3]
      omega
end N4Code
