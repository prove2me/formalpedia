-- Prove2me | Theorems.hex_07.hex_82.Thm_sudoku16_xor_all_71_normalized_84_clue_cases_hold
-- name    : sudoku16_xor_all_71_normalized_84_clue_cases_hold
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T12:24:00.847158+00:00
-- url     : https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90
-- title:
--   The 71 normalized 84-clue branches of the XOR Sudoku classification
-- statement:
--   The 60 unrestricted normalized weights, three weights with an opposite-side condition and eight explicit opposite-side weight patterns exhaust the choices for an 84-cell counterexample. In each branch a counterexample would meet every short change and escape every residual orbit.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_all_71_normalized_84_clue_cases_hold : ∀ i : Fin 71, sudoku16_xor_84_normalized_case i := by sorry
