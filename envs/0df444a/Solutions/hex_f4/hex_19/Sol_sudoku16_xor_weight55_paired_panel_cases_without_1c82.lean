-- Prove2me | solution 1 for sudoku16_xor_weight55_paired_panel_cases_without_1c82
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:52:19.476214+00:00
-- url     : https://prove2.me/submissions/863498a7-82a4-48d0-807f-93ab6511bd6d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_08.hex_86.Def_sudoku16_xor_weight55_exterior_catalogue
import Theorems.hex_b4.hex_ea.Thm_sudoku16_xor_weight55_first_deduction_block
import Theorems.hex_26.hex_42.Thm_sudoku16_xor_weight55_exterior_catalogue_covers_prefix_relaxation
import Theorems.hex_af.hex_29.Thm_sudoku16_xor_weight55_all_exterior_completions_excluded
theorem solution : ∀ u ∈ Weight55Panels.patterns, ∀ v ∈ Weight55Panels.patterns.filter (· != 0x1c82), ∀ a : Nat → Bool, Weight55Panels.Matches a 7 u → Weight55Panels.Matches a 13 v → ¬ (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) := by
  intro _ _ _ _ a _ _ core
  have prefixModel := sudoku16_xor_weight55_first_deduction_block a core
  have ext : Weight55Exterior.Model a := fun j hj _ => prefixModel j hj
  obtain ⟨t,matcht⟩ := sudoku16_xor_weight55_exterior_catalogue_covers_prefix_relaxation a ext
  exact sudoku16_xor_weight55_all_exterior_completions_excluded a core t matcht
