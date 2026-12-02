-- Prove2me | Theorems.hex_30.hex_c7.Thm_sudoku16_xor_84_normalized_weight_17_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_17_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:18.400644+00:00
-- url     : https://prove2.me/theorems/30c7b86f-d2a9-5402-a766-60435cc11cd5
-- title:
--   84-clue XOR Sudoku case 15 — weight 17
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 15. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 5, 5, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 15 of the finite classification. Its computational audit entry is `whole-17`, with 198,467 initial clauses and 1,039,757 independently replayed deductions. Input SHA-256 `3eb8499424cd3b504ff056b4438dc2adbabe493e3cdadd359cfd0321f2282513`. Proof stream SHA-256 `43d6ad55fb6ef313dc4bf0229ec302d76adbf316a8f7e42a002291f37ea76923`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 15; audit.json, job whole-17.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_17_is_excluded : sudoku16_xor_84_normalized_case 15 := by sorry
