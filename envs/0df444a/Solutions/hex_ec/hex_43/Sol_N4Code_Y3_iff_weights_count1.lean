-- Prove2me | solution 1 for N4Code.Y3_iff_weights_count1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:44.898795+00:00
-- url     : https://prove2.me/submissions/ae692d68-449e-4563-ad27-3ef8f528bda2

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_c5.hex_cf.Thm_N4Code_Y3_iff_col1
import Theorems.hex_b2.hex_c8.Thm_N4Code_dRow0_of_type1356
import Theorems.hex_1b.hex_0b.Thm_N4Code_dRow1_of_type1356
import Theorems.hex_53.hex_a0.Thm_N4Code_dRow2_of_type1356
import Theorems.hex_68.hex_87.Thm_N4Code_dRow3_of_type1356
import Theorems.hex_32.hex_98.Thm_N4Code_w_i_eq_of_single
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
    (h1 : count C 1 = 1) (hcol : C t = col1) :
    Y3 C t y ↔ y t = true ∧
      ((count C 5 + count C 6 ≥ 2 * (w_i C 5 y + w_i C 6 y) ∧
          count C 3 + count C 6 = 2 * (w_i C 3 y + w_i C 6 y) ∧
          count C 3 + count C 5 ≥ 2 * (w_i C 3 y + w_i C 5 y) + 1) ∨
        (2 * (w_i C 5 y + w_i C 6 y) ≥ count C 5 + count C 6 + 1 ∧
          count C 3 + 2 * w_i C 5 y = count C 5 + 2 * w_i C 3 y ∧
          count C 3 + 2 * w_i C 6 y ≥ count C 6 + 2 * w_i C 3 y + 1)) := by
  have hw1 (hyt : y t = true) : w_i C 1 y = 1 := by
    exact w_i_eq_of_single C 1 t y h1 (by rw [hcol]; decide) hyt
  have hw3le : w_i C 3 y ≤ count C 3 := w_i_le_count C 3 y
  have hw5le : w_i C 5 y ≤ count C 5 := w_i_le_count C 5 y
  have hw6le : w_i C 6 y ≤ count C 6 := w_i_le_count C 6 y
  rw [Y3_iff_col1 C t y hcol]
  constructor
  · intro h
    rcases h with ⟨hyt, hd3ge, hd2min⟩
    have hw1' : w_i C 1 y = 1 := hw1 hyt
    have hd0 : dRow C 0 y = 1 + w_i C 3 y + w_i C 5 y + w_i C 6 y := by
      rw [dRow0_of_type1356 C htypes y, hw1']
    have hd1 : dRow C 1 y =
        1 + w_i C 3 y + (count C 5 - w_i C 5 y) + (count C 6 - w_i C 6 y) := by
      rw [dRow1_of_type1356 C htypes y, hw1']
    have hd2' : dRow C 2 y =
        1 + (count C 3 - w_i C 3 y) + w_i C 5 y + (count C 6 - w_i C 6 y) := by
      rw [dRow2_of_type1356 C htypes y, hw1']
    have hd3 : dRow C 3 y =
        (count C 3 - w_i C 3 y) + (count C 5 - w_i C 5 y) + w_i C 6 y := by
      rw [dRow3_of_type1356 C htypes y, hw1', h1]
      simp
    by_cases h01 : dRow C 0 y ≤ dRow C 1 y
    · refine ⟨hyt, ?_⟩
      left
      rw [min_eq_left h01] at hd2min
      rw [hd0, hd1, hd3] at hd3ge
      rw [hd2'] at hd2min
      rw [hd0] at hd2min
      exact ⟨by omega, by omega, by omega⟩
    · refine ⟨hyt, ?_⟩
      right
      have h10 : dRow C 1 y < dRow C 0 y := lt_of_not_ge h01
      rw [min_eq_right (le_of_lt h10)] at hd2min
      rw [hd0, hd1, hd3] at hd3ge
      rw [hd2'] at hd2min
      rw [hd1] at hd2min
      exact ⟨by omega, by omega, by omega⟩
  · intro h
    rcases h with ⟨hyt, hcases⟩
    have hw1' : w_i C 1 y = 1 := hw1 hyt
    rcases hcases with hleft | hright
    · refine ⟨hyt, ?_, ?_⟩
      · rw [dRow0_of_type1356 C htypes y, dRow1_of_type1356 C htypes y,
            dRow3_of_type1356 C htypes y, hw1', h1]
        have h01arith : 1 + w_i C 3 y + w_i C 5 y + w_i C 6 y ≤
            1 + w_i C 3 y + (count C 5 - w_i C 5 y) + (count C 6 - w_i C 6 y) := by omega
        rw [min_eq_left h01arith]
        omega
      · rw [dRow0_of_type1356 C htypes y, dRow1_of_type1356 C htypes y,
            dRow2_of_type1356 C htypes y, hw1']
        have h01arith : 1 + w_i C 3 y + w_i C 5 y + w_i C 6 y ≤
            1 + w_i C 3 y + (count C 5 - w_i C 5 y) + (count C 6 - w_i C 6 y) := by omega
        rw [min_eq_left h01arith]
        omega
    · refine ⟨hyt, ?_, ?_⟩
      · rw [dRow0_of_type1356 C htypes y, dRow1_of_type1356 C htypes y,
            dRow3_of_type1356 C htypes y, hw1', h1]
        have h10arith : 1 + w_i C 3 y + (count C 5 - w_i C 5 y) + (count C 6 - w_i C 6 y) <
            1 + w_i C 3 y + w_i C 5 y + w_i C 6 y := by omega
        rw [min_eq_right (le_of_lt h10arith)]
        omega
      · rw [dRow0_of_type1356 C htypes y, dRow1_of_type1356 C htypes y,
            dRow2_of_type1356 C htypes y, hw1']
        have h10arith : 1 + w_i C 3 y + (count C 5 - w_i C 5 y) + (count C 6 - w_i C 6 y) <
            1 + w_i C 3 y + w_i C 5 y + w_i C 6 y := by omega
        rw [min_eq_right (le_of_lt h10arith)]
        omega
end N4Code
