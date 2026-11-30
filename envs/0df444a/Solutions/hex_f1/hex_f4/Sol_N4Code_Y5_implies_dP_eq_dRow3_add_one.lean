-- Prove2me | solution 1 for N4Code.Y5_implies_dP_eq_dRow3_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:11.715238+00:00
-- url     : https://prove2.me/submissions/7997bbf8-f430-4e32-a4d6-dea78f92a721

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_4a.hex_a0.Thm_N4Code_dRow_ge_one_of_mismatch
import Theorems.hex_13.hex_0b.Thm_N4Code_dPp_eq_col1
import Theorems.hex_78.hex_ec.Thm_N4Code_dOp_eq_min_col1
import Theorems.hex_8d.hex_ed.Thm_N4Code_Y5_implies_htrue

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (hy : Y5 C t y) : dP C y = dRow C 3 y + 1 := by
  rcases hy with ⟨hpp_eq, hop_eq, hlt⟩
  have hyt : y t = true := Y5_implies_htrue C t y hcol ⟨hpp_eq, hop_eq, hlt⟩
  have hdPp : dPp C t y = dP C y - 1 := (dPp_eq_col1 C t y hcol).1 hyt
  have hdO : dO C y = dP C y - 1 := by
    rw [← hpp_eq, hdPp]
  have hdOp : dOp C t y = dP C y := hop_eq
  have hdOp' : dOp C t y = dO C y + 1 := by
    rw [hdOp, hdO]
    have hge : 1 ≤ dP C y := by
      unfold dP
      have hne : y t ≠ row C ⟨2, by decide⟩ t := by
        simp [row, hcol, colBit, col1, hyt]
      exact dRow_ge_one_of_mismatch C ⟨2, by decide⟩ t y hne
    omega
  have hdOp_min : dOp C t y =
      min (dRow C 0 y - 1) (min (dRow C 1 y - 1) (dRow C 3 y + 1)) :=
    dOp_eq_min_col1 C t y hcol hyt
  have hdOp_le0 : dOp C t y ≤ dRow C 0 y - 1 := by
    rw [hdOp_min]
    exact Nat.min_le_left _ _
  have hdOp_le1 : dOp C t y ≤ dRow C 1 y - 1 := by
    rw [hdOp_min]
    exact le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have hnot0 : dO C y ≠ dRow C 0 y := by
    intro h
    have hle : dO C y + 1 ≤ dRow C 0 y - 1 := by omega
    have hle' : dRow C 0 y - 1 < dO C y + 1 := by omega
    omega
  have hnot1 : dO C y ≠ dRow C 1 y := by
    intro h
    have hle : dO C y + 1 ≤ dRow C 1 y - 1 := by omega
    omega
  have hdO_eq : dO C y = dRow C 3 y := by
    have hdO_def : dO C y = min (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y)) := rfl
    by_cases h03 : dRow C 0 y ≤ min (dRow C 1 y) (dRow C 3 y)
    · have hdO0 : dO C y = dRow C 0 y := by
        rw [hdO_def, min_eq_left h03]
      exfalso
      exact hnot0 hdO0
    · have h03' : min (dRow C 1 y) (dRow C 3 y) < dRow C 0 y := lt_of_not_ge h03
      by_cases h13 : dRow C 1 y ≤ dRow C 3 y
      · have hdO1 : dO C y = dRow C 1 y := by
          rw [hdO_def, min_eq_right (le_of_lt h03'), min_eq_left h13]
        exfalso
        exact hnot1 hdO1
      · have h31 : dRow C 3 y < dRow C 1 y := lt_of_not_ge h13
        rw [hdO_def, min_eq_right (le_of_lt h03'), min_eq_right (le_of_lt h31)]
  omega
end N4Code
