-- Prove2me | solution 1 for N4Code.Y3_iff_col1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:42:05.586421+00:00
-- url     : https://prove2.me/submissions/d271b8dc-7439-4b14-8474-ad0e7ca4b508

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_55.hex_01.Thm_N4Code_Y3_implies_dRow2_eq_dRow0_or_dRow1
import Theorems.hex_d3.hex_77.Thm_N4Code_Y3_implies_htrue
import Theorems.hex_78.hex_ec.Thm_N4Code_dOp_eq_min_col1
import Theorems.hex_13.hex_0b.Thm_N4Code_dPp_eq_col1
import Theorems.hex_4a.hex_a0.Thm_N4Code_dRow_ge_one_of_mismatch


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col1) :
    Y3 C t y ↔ y t = true ∧ dRow C 3 y ≥ min (dRow C 0 y) (dRow C 1 y) ∧
      dRow C 2 y = min (dRow C 0 y) (dRow C 1 y) := by
  constructor
  · intro hy
    have hyt : y t = true := Y3_implies_htrue C t y hcol hy
    have hd2 : dRow C 2 y = min (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y)) := by
      rcases hy with ⟨_hpp, _hlt, hdP⟩
      unfold dP dO at hdP
      simpa [dRow, row0, row1, row2, row3] using hdP
    rcases Y3_implies_dRow2_eq_dRow0_or_dRow1 C t y hcol hy with hd0 | hd1
    · have hmin : min (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y)) = dRow C 0 y := by
        rw [← hd2, hd0]
      have hle0 : dRow C 0 y ≤ dRow C 1 y := by
        exact le_trans (min_eq_left_iff.mp hmin) (Nat.min_le_left _ _)
      have hle3 : dRow C 0 y ≤ dRow C 3 y := by
        exact le_trans (min_eq_left_iff.mp hmin) (Nat.min_le_right _ _)
      refine ⟨hyt, ?_, ?_⟩
      · rw [min_eq_left hle0]
        exact hle3
      · rw [min_eq_left hle0]
        exact hd0
    · have hmin : min (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y)) = dRow C 1 y := by
        rw [← hd2, hd1]
      have hle1 : dRow C 1 y ≤ dRow C 0 y := by
        have hmm := Nat.min_le_left (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y))
        rw [hmin] at hmm
        exact hmm
      have hle3 : dRow C 1 y ≤ dRow C 3 y := by
        have hmm := Nat.min_le_right (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y))
        rw [hmin] at hmm
        exact le_trans hmm (Nat.min_le_right _ _)
      refine ⟨hyt, ?_, ?_⟩
      · rw [min_eq_right hle1]
        exact hle3
      · rw [min_eq_right hle1]
        exact hd1
  · intro h
    rcases h with ⟨hyt, hd3ge, hd2min⟩
    constructor
    · have hdPp : dPp C t y = dP C y - 1 := (dPp_eq_col1 C t y hcol).1 hyt
      have hdOp_min : dOp C t y =
          min (dRow C 0 y - 1) (min (dRow C 1 y - 1) (dRow C 3 y + 1)) :=
        dOp_eq_min_col1 C t y hcol hyt
      rw [hdPp, hdOp_min]
      by_cases h01 : dRow C 0 y ≤ dRow C 1 y
      · have hd0 : dRow C 2 y = dRow C 0 y := by
          rw [hd2min, min_eq_left h01]
        have hle0 : dRow C 0 y - 1 ≤ dRow C 1 y - 1 := by omega
        have hle1 : dRow C 0 y - 1 ≤ dRow C 3 y + 1 := by
          have hle : dRow C 0 y ≤ dRow C 3 y := by
            rw [← hd2min, hd0] at hd3ge
            exact hd3ge
          omega
        have hdP0 : dP C y = dRow C 0 y := by
          change dRow C ⟨2, by decide⟩ y = dRow C 0 y
          exact hd0
        rw [hdP0]
        rw [min_eq_left (le_min hle0 hle1)]
      · have h01' : dRow C 1 y < dRow C 0 y := lt_of_not_ge h01
        have hd1 : dRow C 2 y = dRow C 1 y := by
          rw [hd2min, min_eq_right (le_of_lt h01')]
        have hle1 : dRow C 1 y - 1 ≤ dRow C 0 y - 1 := by omega
        have hle2 : dRow C 1 y - 1 ≤ dRow C 3 y + 1 := by
          have hle : dRow C 1 y ≤ dRow C 3 y := by
            rw [← hd2min, hd1] at hd3ge
            exact hd3ge
          omega
        have hdP1 : dP C y = dRow C 1 y := by
          change dRow C ⟨2, by decide⟩ y = dRow C 1 y
          exact hd1
        rw [hdP1]
        have hinner : min (dRow C 1 y - 1) (dRow C 3 y + 1) = dRow C 1 y - 1 :=
          Nat.min_eq_left hle2
        rw [hinner]
        exact (Nat.min_eq_right hle1).symm
    · constructor
      · have hdPp : dPp C t y = dP C y - 1 := (dPp_eq_col1 C t y hcol).1 hyt
        have hdP : dP C y = dRow C 2 y := by
          unfold dP
          rfl
        rw [hdPp, hdP]
        have hge : 1 ≤ dRow C 2 y := by
          unfold dRow
          have hne : y t ≠ row C ⟨2, by decide⟩ t := by
            simp [row, hcol, colBit, col1, hyt]
          exact dRow_ge_one_of_mismatch C ⟨2, by decide⟩ t y hne
        omega
      · have hdP : dP C y = dRow C 2 y := by
          unfold dP
          rfl
        have hdO : dO C y = min (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y)) := rfl
        rw [hdP, hdO, hd2min]
        rw [← Nat.min_assoc, min_eq_left hd3ge]
end N4Code
