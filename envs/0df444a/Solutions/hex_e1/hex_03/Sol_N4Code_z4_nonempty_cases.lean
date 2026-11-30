-- Prove2me | solution 1 for N4Code.z4_nonempty_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:16:04.70526+00:00
-- url     : https://prove2.me/submissions/2f089462-e5a2-470a-82b9-e5592e540fdb

import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_1d.hex_69.Thm_N4Code_z4_nonempty_of_table

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t₁ t₂ : Fin n) (htne : t₁ ≠ t₂)
    (h1 : C t₁ = col1) (h7 : C t₂ = col7) (h07 : Columns07 C)
    (_h : Odd (hammingDist (row1 C) (row2 C)))
    (hcase :
      (Odd (count C 2) ∧ Even (count C 3) ∧ Even (count C 4) ∧ Even (count C 5)) ∨
        (Odd (count C 2) ∧ Odd (count C 3) ∧ Odd (count C 4) ∧ Even (count C 5)) ∨
        (Odd (count C 2) ∧ Even (count C 3) ∧ Odd (count C 4) ∧ Odd (count C 5)) ∨
        (Even (count C 2) ∧ Odd (count C 3) ∧ Odd (count C 4) ∧ Odd (count C 5))) :
    ∃ y : Word n, Z41 C t₁ t₂ y := by
  have ht1 : colVal (C t₁) = 1 := by rw [h1]; decide
  have ht2 : colVal (C t₂) = 7 := by rw [h7]; decide
  have hc1 : 1 ≤ count C 1 := count_pos_of_colVal C t₁ ht1
  have hc7 : 1 ≤ count C 7 := count_pos_of_colVal C t₂ ht2
  rcases hcase with hcase | hcase | hcase | hcase
  · -- case 1: |2| odd, |3|,|4|,|5| even
    rcases hcase with ⟨h2o, h3e, h4e, h5e⟩
    rcases h2o with ⟨p2, hp2⟩
    rcases h3e with ⟨p3, hp3⟩
    rcases h4e with ⟨p4, hp4⟩
    rcases h5e with ⟨p5, hp5⟩
    refine z4_nonempty_of_table C t₁ t₂ htne h1 h7 h07 1 (p2 + 1) p3 p4 p5 (count C 6)
      (count C 7 - 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rfl
    · omega
    · rw [hp2, hp3, hp4, hp5]
      omega
    · rw [hp2, hp3]
      omega
    · rw [hp2]
      omega
  · -- case 4: |2|,|3|,|4| odd, |5| even
    rcases hcase with ⟨h2o, h3o, h4o, h5e⟩
    rcases h2o with ⟨p2, hp2⟩
    rcases h3o with ⟨p3, hp3⟩
    rcases h4o with ⟨p4, hp4⟩
    rcases h5e with ⟨p5, hp5⟩
    refine z4_nonempty_of_table C t₁ t₂ htne h1 h7 h07 1 (p2 + 1) (p3 + 1) (p4 + 1) p5
      (count C 6) (count C 7 - 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rfl
    · omega
    · rw [hp2, hp3, hp4, hp5]
      omega
    · rw [hp2, hp3]
      omega
    · rw [hp2]
      omega
  · -- case 5: |2|,|4|,|5| odd, |3| even
    rcases hcase with ⟨h2o, h3e, h4o, h5o⟩
    rcases h2o with ⟨p2, hp2⟩
    rcases h3e with ⟨p3, hp3⟩
    rcases h4o with ⟨p4, hp4⟩
    rcases h5o with ⟨p5, hp5⟩
    refine z4_nonempty_of_table C t₁ t₂ htne h1 h7 h07 1 (p2 + 1) p3 (p4 + 1) p5
      (count C 6) (count C 7 - 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rfl
    · omega
    · rw [hp2, hp3, hp4, hp5]
      omega
    · rw [hp2, hp3]
      omega
    · rw [hp2, hp5]
      omega
  · -- case 6: |3|,|4|,|5| odd, |2| even
    rcases hcase with ⟨h2e, h3o, h4o, h5o⟩
    rcases h2e with ⟨p2, hp2⟩
    rcases h3o with ⟨p3, hp3⟩
    rcases h4o with ⟨p4, hp4⟩
    rcases h5o with ⟨p5, hp5⟩
    refine z4_nonempty_of_table C t₁ t₂ htne h1 h7 h07 1 p2 (p3 + 1) (p4 + 1) p5
      (count C 6) (count C 7 - 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rfl
    · omega
    · rw [hp2, hp3, hp4, hp5]
      omega
    · rw [hp3]
      omega
    · rw [hp2, hp5]
      omega
end N4Code
