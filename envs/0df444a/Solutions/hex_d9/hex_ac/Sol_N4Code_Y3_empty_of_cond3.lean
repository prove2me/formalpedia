-- Prove2me | solution 1 for N4Code.Y3_empty_of_cond3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:53.587589+00:00
-- url     : https://prove2.me/submissions/2419abfe-669a-4602-a139-9bb10497b83e

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_d3.hex_77.Thm_N4Code_Y3_implies_htrue
import Theorems.hex_55.hex_01.Thm_N4Code_Y3_implies_dRow2_eq_dRow0_or_dRow1
import Theorems.hex_d5.hex_70.Thm_N4Code_dRow_ij_sum_parity_odd
import Theorems.hex_4b.hex_16.Thm_N4Code_hammingDist_row0_row2_eq
import Theorems.hex_af.hex_03.Thm_N4Code_Y3_implies_dRow2_le_13
import Theorems.hex_38.hex_bb.Thm_N4Code_Y3_implies_dRow2_le_0
import Theorems.hex_31.hex_82.Thm_N4Code_dRow03_columns07
import Theorems.hex_8f.hex_30.Thm_N4Code_dRow12_columns07
import Theorems.hex_32.hex_98.Thm_N4Code_w_i_eq_of_single
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (hcol : C t = col1) (h07 : Columns07 C)
    (h1 : count C 1 = 1) (h2 : count C 2 = 0) (h4 : count C 4 = 0)
    (h6 : count C 6 = 0) (h7 : count C 7 = 0)
    (h3o : Odd (count C 3)) (_h5o : Odd (count C 5)) :
    ∀ y : Word n, ¬ Y3 C t y := by
  intro y hy
  have hyt : y t = true := Y3_implies_htrue C t y hcol hy
  have hw1 : w_i C 1 y = 1 :=
    w_i_eq_of_single C 1 t y h1 (by rw [hcol]; decide) hyt
  have hw2 : w_i C 2 y = 0 := by
    have h := w_i_le_count C 2 y
    omega
  have hw4 : w_i C 4 y = 0 := by
    have h := w_i_le_count C 4 y
    omega
  have hw6 : w_i C 6 y = 0 := by
    have h := w_i_le_count C 6 y
    omega
  have hw7 : w_i C 7 y = 0 := by
    have h := w_i_le_count C 7 y
    omega
  have hw3 : w_i C 3 y ≤ count C 3 := w_i_le_count C 3 y
  have hw5 : w_i C 5 y ≤ count C 5 := w_i_le_count C 5 y
  rcases dRow03_columns07 C y h07 with ⟨hd0, hd3⟩
  rcases dRow12_columns07 C y h07 with ⟨hd1, hd2⟩
  have hsum14 : dRow C 0 y + dRow C 3 y =
      2 * w_i C 0 y + count C 3 + count C 5 + 1 := by
    rw [hd0, hd3]
    omega
  have hsum23 : dRow C 1 y + dRow C 2 y =
      2 * w_i C 0 y + count C 3 + count C 5 + 2 := by
    rw [hd1, hd2]
    omega
  rcases Y3_implies_dRow2_eq_dRow0_or_dRow1 C t y hcol hy with h20 | h21
  · -- Y3^1: parity contradiction (w(c1,c3) = |3| odd)
    have hw02 : hammingDist (row0 C) (row2 C) = count C 3 := by
      rw [hammingDist_row0_row2_eq C h07, h2, h6, h7]
      simp
    have hodd : Odd (hammingDist (row0 C) (row2 C)) := by
      rwa [hw02]
    have hsum02_odd : Odd (dRow C 0 y + dRow C 2 y) :=
      (dRow_ij_sum_parity_odd C ⟨0, by decide⟩ ⟨2, by decide⟩ y).mpr hodd
    have heven : Even (dRow C 0 y + dRow C 2 y) := by
      rw [h20]
      exact ⟨dRow C 2 y, by omega⟩
    rcases hsum02_odd with ⟨l, hl⟩
    rcases heven with ⟨m, hm⟩
    omega
  · -- Y3^2: exact sum contradiction
    have h20le := Y3_implies_dRow2_le_0 C t y hy
    have h23le := (Y3_implies_dRow2_le_13 C t y hy).2
    have h14lt : dRow C 0 y + dRow C 3 y < dRow C 1 y + dRow C 2 y := by
      rw [hsum14, hsum23]
      omega
    have h14ge : dRow C 0 y + dRow C 3 y ≥ dRow C 1 y + dRow C 2 y := by
      rw [h21]
      omega
    omega
end N4Code
