-- Prove2me | solution 1 for N4Code.one_bit_flip_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:14.189509+00:00
-- url     : https://prove2.me/submissions/d1946da5-70ac-4063-87c5-5f44117a3b36

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_ff.hex_cc.Thm_N4Code_Y5_empty_of_even_w23
import Theorems.hex_17.hex_4e.Thm_N4Code_Y1_Y2_disjoint
import Theorems.hex_8e.hex_7b.Thm_N4Code_Y1_Y4_disjoint
import Theorems.hex_05.hex_c4.Thm_N4Code_Y2_Y3_disjoint
import Theorems.hex_fd.hex_f5.Thm_N4Code_Y3_Y4_disjoint
import Theorems.hex_c2.hex_f3.Thm_N4Code_compare_bij_strict
import Theorems.hex_95.hex_47.Thm_N4Code_y_mem
import Theorems.hex_8e.hex_fa.Thm_N4Code_y_rel_1
import Theorems.hex_bc.hex_d8.Thm_N4Code_y_rel_2
import Theorems.hex_8c.hex_35.Thm_N4Code_y_rel_3
import Theorems.hex_66.hex_d9.Thm_N4Code_y_rel_4


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col1) (hcol' : C' t = col3)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (heven : Even (hammingDist (row2 C) (row3 C)))
    (hY3 : ∃ y : Word n, Y3 C t y) :
    UniversalStrictBetter C' C := by
  have h5 : ∀ y : Word n, ¬ Y5 C t y := Y5_empty_of_even_w23 C t hcol heven
  let S : Finset (Word n) := Finset.univ.filter (Y3 C t)
  have hgt : ∀ y : Word n, y ∈ S → dCode C y > dCode C' (g1 C t y) := by
    intro y hy
    have h3 : Y3 C t y := (Finset.mem_filter.mp hy).2
    have h := (y_rel_3 C C' t hcol hcol' hsame h3).2
    simp [g1, h3]
    omega
  have heq : ∀ y : Word n, y ∉ S → dCode C y = dCode C' (g1 C t y) := by
    intro y hy
    have h3 : ¬ Y3 C t y := by
      intro h3
      exact hy (Finset.mem_filter.mpr ⟨by simp, h3⟩)
    have hy14 : Y1 C t y ∨ Y2 C t y ∨ Y4 C t y := by
      rcases y_mem C t y with hy' | hy' | hy' | hy' | hy'
      · exact Or.inl hy'
      · exact Or.inr (Or.inl hy')
      · exfalso; exact h3 hy'
      · exact Or.inr (Or.inr hy')
      · exfalso; exact h5 y hy'
    rcases hy14 with hy1 | hy2 | hy4
    · have h := y_rel_1 C C' t hcol hcol' hsame hy1
      simp [g1, hy1, h.1]
    · have h1 : ¬ Y1 C t y := fun hy1 => Y1_Y2_disjoint C t y ⟨hy1, hy2⟩
      have h3' : ¬ Y3 C t y := fun hy3 => Y2_Y3_disjoint C t y ⟨hy2, hy3⟩
      have hg1 : g1 C t y = flipBit t y := by
        simp [g1, h1, h3']
      rw [hg1]
      exact (y_rel_2 C C' t hcol hcol' hsame hy2).1
    · have h1 : ¬ Y1 C t y := fun hy1 => Y1_Y4_disjoint C t y ⟨hy1, hy4⟩
      have h3' : ¬ Y3 C t y := fun hy3 => Y3_Y4_disjoint C t y ⟨hy3, hy4⟩
      have hg1 : g1 C t y = flipBit t y := by
        simp [g1, h1, h3']
      rw [hg1]
      exact (y_rel_4 C C' t hcol hcol' hsame hy4).2.1
  rcases hY3 with ⟨y, hy⟩
  exact compare_bij_strict C C' S (g1Equiv C t) hgt heq
    ⟨y, Finset.mem_filter.mpr ⟨by simp, hy⟩⟩
end N4Code
