-- Prove2me | solution 1 for CurvedGaugeTricklingDown.all_minus_simplex_exact_dimensional_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:09:11.49534+00:00
-- url     : https://prove2.me/submissions/296c0797-8724-4c41-a635-fc5caa635d68

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE
import Theorems.hex_9d.hex_58.Thm_CurvedGaugeTricklingDown_z2_iterated_contraction_formula

open CurvedGaugeTricklingDown

theorem solution (D : Nat) (hD : D ≥ 2) :
    z2Iter 1 1 (D - 1) = (1, (D : Int)) ∧ z2Iter 1 2 (D - 2) = (1, (D : Int)) := by
  constructor
  · rw [z2_iterated_contraction_formula]
    have h1 : (1 : Int) + ((D - 1 : Nat) : Int) * 1 = (D : Int) := by omega
    rw [h1]
  · rw [z2_iterated_contraction_formula]
    have h2 : (2 : Int) + ((D - 2 : Nat) : Int) * 1 = (D : Int) := by omega
    rw [h2]
