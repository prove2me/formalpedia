-- Prove2me | solution 1 for N4Code.y3_nonempty_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:36.417125+00:00
-- url     : https://prove2.me/submissions/6ad00f26-faa2-435a-a5ab-b5571f87cceb

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_30.hex_a8.Thm_N4Code_hammingDist_row2_row3_eq
import Theorems.hex_5d.hex_e5.Thm_N4Code_y3_nonempty_of_table
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (hcol : C t = col1) (h07 : Columns07 C)
    (heven : Even (hammingDist (row2 C) (row3 C)))
    (hcase :
      (Even (count C 2) ∧ Even (count C 3) ∧ Even (count C 6) ∧ Even (count C 7)) ∨
      (Odd (count C 2) ∧ Odd (count C 3) ∧ Odd (count C 6) ∧ Odd (count C 7)) ∨
      (Odd (count C 2) ∧ Odd (count C 3) ∧ Even (count C 6) ∧ Even (count C 7)) ∨
      (Odd (count C 2) ∧ Even (count C 3) ∧ Odd (count C 6) ∧ Even (count C 7)) ∨
      (Odd (count C 2) ∧ Even (count C 3) ∧ Even (count C 6) ∧ Odd (count C 7)) ∨
      (Even (count C 2) ∧ Odd (count C 3) ∧ Even (count C 6) ∧ Odd (count C 7)) ∨
      (Even (count C 2) ∧ Even (count C 3) ∧ Odd (count C 6) ∧ Odd (count C 7))) :
    ∃ y : Word n, Y3 C t y := by
  have hc1 : 1 ≤ count C 1 := count_pos_of_colVal C t (by rw [hcol]; decide)
  have h156_even : Even (count C 1 + count C 2 + count C 5 + count C 6) := by
    rw [hammingDist_row2_row3_eq C h07] at heven
    exact heven
  have h15_ge2_of_even26sum : Even (count C 2 + count C 6) →
      2 ≤ count C 1 + count C 5 := by
    intro h26e
    have h15e : Even (count C 1 + count C 5) := by
      rcases h156_even with ⟨m, hm⟩
      rcases h26e with ⟨a, ha⟩
      exact ⟨m - a, by omega⟩
    rcases h15e with ⟨k, hk⟩
    omega
  rcases hcase with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · -- case 1: all even
    rcases h1 with ⟨h2e, h3e, h6e, h7e⟩
    rcases h2e with ⟨p2, hp2⟩
    rcases h3e with ⟨p3, hp3⟩
    rcases h6e with ⟨p6, hp6⟩
    rcases h7e with ⟨p7, hp7⟩
    have h15 : 2 ≤ count C 1 + count C 5 := by
      apply h15_ge2_of_even26sum
      exact ⟨p2 + p6, by omega⟩
    refine y3_nonempty_of_table C t hcol h07 1 p2 p3 0 0 p6 p7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hp2, hp3, hp6, hp7]
      omega
    · omega
    · rw [hp3, hp7]
      omega
  · -- case 2: all odd
    rcases h2 with ⟨h2o, h3o, h6o, h7o⟩
    rcases h2o with ⟨p2, hp2⟩
    rcases h3o with ⟨p3, hp3⟩
    rcases h6o with ⟨p6, hp6⟩
    rcases h7o with ⟨p7, hp7⟩
    refine y3_nonempty_of_table C t hcol h07 1 (p2 + 1) p3 0 0 (p6 + 1) p7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hp2, hp3, hp6, hp7]
      omega
    · omega
    · rw [hp3, hp7]
      omega
  · -- case 3: |2|,|3| odd; |6|,|7| even
    rcases h3 with ⟨h2o, h3o, h6e, h7e⟩
    rcases h2o with ⟨p2, hp2⟩
    rcases h3o with ⟨p3, hp3⟩
    rcases h6e with ⟨p6, hp6⟩
    rcases h7e with ⟨p7, hp7⟩
    refine y3_nonempty_of_table C t hcol h07 1 (p2 + 1) p3 0 0 p6 p7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hp2, hp3, hp6, hp7]
      omega
    · omega
    · rw [hp3, hp7]
      omega
  · -- case 4: |2|,|6| odd; |3|,|7| even
    rcases h4 with ⟨h2o, h3e, h6o, h7e⟩
    rcases h2o with ⟨p2, hp2⟩
    rcases h3e with ⟨p3, hp3⟩
    rcases h6o with ⟨p6, hp6⟩
    rcases h7e with ⟨p7, hp7⟩
    have h15 : 2 ≤ count C 1 + count C 5 := by
      apply h15_ge2_of_even26sum
      exact ⟨p2 + p6 + 1, by omega⟩
    refine y3_nonempty_of_table C t hcol h07 1 (p2 + 1) p3 0 0 p6 p7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hp2, hp3, hp6, hp7]
      omega
    · omega
    · rw [hp3, hp7]
      omega
  · -- case 5: |2|,|7| odd; |3|,|6| even
    rcases h5 with ⟨h2o, h3e, h6e, h7o⟩
    rcases h2o with ⟨p2, hp2⟩
    rcases h3e with ⟨p3, hp3⟩
    rcases h6e with ⟨p6, hp6⟩
    rcases h7o with ⟨p7, hp7⟩
    refine y3_nonempty_of_table C t hcol h07 1 (p2 + 1) p3 0 0 p6 p7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hp2, hp3, hp6, hp7]
      omega
    · omega
    · rw [hp3, hp7]
      omega
  · -- case 6: |3|,|7| odd; |2|,|6| even
    rcases h6 with ⟨h2e, h3o, h6e, h7o⟩
    rcases h2e with ⟨p2, hp2⟩
    rcases h3o with ⟨p3, hp3⟩
    rcases h6e with ⟨p6, hp6⟩
    rcases h7o with ⟨p7, hp7⟩
    have h15 : 2 ≤ count C 1 + count C 5 := by
      apply h15_ge2_of_even26sum
      exact ⟨p2 + p6, by omega⟩
    refine y3_nonempty_of_table C t hcol h07 1 p2 (p3 + 1) 0 0 p6 p7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hp2, hp3, hp6, hp7]
      omega
    · omega
    · rw [hp3, hp7]
      omega
  · -- case 7: |6|,|7| odd; |2|,|3| even
    rcases h7 with ⟨h2e, h3e, h6o, h7o⟩
    rcases h2e with ⟨p2, hp2⟩
    rcases h3e with ⟨p3, hp3⟩
    rcases h6o with ⟨p6, hp6⟩
    rcases h7o with ⟨p7, hp7⟩
    refine y3_nonempty_of_table C t hcol h07 1 p2 p3 0 0 (p6 + 1) p7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hp2, hp3, hp6, hp7]
      omega
    · omega
    · rw [hp3, hp7]
      omega
end N4Code
