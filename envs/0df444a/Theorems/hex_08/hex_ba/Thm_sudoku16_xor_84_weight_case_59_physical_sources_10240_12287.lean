-- Prove2me | Theorems.hex_08.hex_ba.Thm_sudoku16_xor_84_weight_case_59_physical_sources_10240_12287
-- name    : sudoku16_xor_84_weight_case_59_physical_sources_10240_12287
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T13:50:41.863095+00:00
-- url     : https://prove2.me/theorems/08ba6d80-814c-5cb1-980f-f7a2e023f593
-- title:
--   Physical sources of 84-clue XOR Sudoku constraints 10240 through 12287 in weight case 59
-- statement:
--   Each of these 2,048 constraints has a checked explanation in the cells and panel weights of the 16 × 16 XOR Sudoku grid. The interval covers original constraint indices 10,240 through 12,287 in normalized weight case 59.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_74.hex_ad.Def_sudoku16_xor_84_initial_clause_check
import Definitions.hex_96.hex_3b.Def_sudoku16_xor_84_weight_case_59_clause_satisfied

theorem sudoku16_xor_84_weight_case_59_physical_sources_10240_12287 (j : Nat) (low : 10240≤j) (high : j<12288) : ∃ route, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) route=true := by sorry
