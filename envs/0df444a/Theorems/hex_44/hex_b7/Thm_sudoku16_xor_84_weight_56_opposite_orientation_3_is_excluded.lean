-- Prove2me | Theorems.hex_44.hex_b7.Thm_sudoku16_xor_84_weight_56_opposite_orientation_3_is_excluded
-- name    : sudoku16_xor_84_weight_56_opposite_orientation_3_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:34.789698+00:00
-- url     : https://prove2.me/theorems/44b74ec9-95af-5653-bff5-13ae92fed9fc
-- title:
--   84-clue XOR Sudoku case 66 — weight 56, opposite orientation 3
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 66. The first partition has normalized weight 56. In the opposite partition, the six-clue panels occupy exactly mask number 3 in the published list of eight masks, with five clues in every other panel. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 66 of the finite classification. Its computational audit entry is `transversal-3`, with 31,587 initial clauses and 1,391,004 independently replayed deductions. Input SHA-256 `49b96d9cd1d80b4ec957f987e9711b8f4d64a88284adb93b6c2206babb7ec746`. Proof stream SHA-256 `24acdc1c6dc6bf781489c373a18ef02237a7f0311b19aa5ac26ceca2c96d02a9`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 66; audit.json, job transversal-3.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_weight_56_opposite_orientation_3_is_excluded : sudoku16_xor_84_normalized_case 66 := by sorry
