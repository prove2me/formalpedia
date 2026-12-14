-- Prove2me | Theorems.hex_21.hex_73.Thm_sudoku16_xor_weight55_panel_13_pattern_restriction
-- name    : sudoku16_xor_weight55_panel_13_pattern_restriction
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:12:04.874661+00:00
-- url     : https://prove2.me/theorems/2173c99d-f12e-5aa0-8a3a-4a885c53873b
-- title:
--   Twenty-eight possible words in XOR Sudoku panel 13
-- statement:
--   Every Boolean model of the 16,854-clause weight-55 core agrees on all sixteen cells of panel 13 with one of the 28 displayed five-cell words.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Definitions.hex_5b.hex_c0.Def_sudoku16_xor_weight55_paired_panel_patterns

theorem sudoku16_xor_weight55_panel_13_pattern_restriction : ∀ a : Nat → Bool, (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) → ∃ w ∈ Weight55Panels.patterns, Weight55Panels.Matches a 13 w := by sorry
