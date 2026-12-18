-- Prove2me | Theorems.hex_2f.hex_b8.Thm_sudoku16_xor_weight55_paired_panel_cases
-- name    : sudoku16_xor_weight55_paired_panel_cases
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:20:12.838653+00:00
-- url     : https://prove2.me/theorems/2fb878ec-79f0-5122-8155-7b444122f201
-- title:
--   The 784 paired-panel cases for the weight-55 core
-- statement:
--   For each ordered pair of the 28 specified panel words there is no assignment satisfying the weight-55 core whose restrictions to panels (1,3) and (3,1) are respectively those two words.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Definitions.hex_5b.hex_c0.Def_sudoku16_xor_weight55_paired_panel_patterns

theorem sudoku16_xor_weight55_paired_panel_cases : ∀ u ∈ Weight55Panels.patterns, ∀ v ∈ Weight55Panels.patterns, ∀ a : Nat → Bool, Weight55Panels.Matches a 7 u → Weight55Panels.Matches a 13 v → ¬ (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) := by sorry
