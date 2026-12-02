-- Prove2me | Theorems.hex_13.hex_85.Thm_sudoku16_xor_84_normalized_weight_9_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_9_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:15.642153+00:00
-- url     : https://prove2.me/theorems/13851f49-0603-5f1b-9588-ef6fd8c7bc92
-- title:
--   84-clue XOR Sudoku case 9 — weight 9
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 9. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 6, 5, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 9 of the finite classification. Its computational audit entry is `whole-9`, with 197,031 initial clauses and 1,876,780 independently replayed deductions. Input SHA-256 `5380246dc450d9b79f6e50bd4a6902df4c8bd98a61db610bc96cd3c35326f36a`. Proof stream SHA-256 `92d47bdbeab66ac71e51070808565ff6c29602fbc57de17a3f0f9224b6ab6bc0`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 9; audit.json, job whole-9.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_9_is_excluded : sudoku16_xor_84_normalized_case 9 := by sorry
