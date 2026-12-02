-- Prove2me | Theorems.hex_01.hex_9c.Thm_sudoku16_xor_84_normalized_weight_29_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_29_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:21.875306+00:00
-- url     : https://prove2.me/theorems/019c4c27-5f32-50a8-9e07-f3b47270ee05
-- title:
--   84-clue XOR Sudoku case 27 — weight 29
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 27. The sixteen panel sizes, in normalized order, are 6, 7, 5, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 27 of the finite classification. Its computational audit entry is `whole-29`, with 198,467 initial clauses and 505,844 independently replayed deductions. Input SHA-256 `9fd4ab6145cd78d584f9e09c16d0fb3335157900dd18cf1e3af83e2fcfb4158a`. Proof stream SHA-256 `88cf163192160caa4cca3b34ea9a08853c9706bb8b78372f5f8a0d226db1daf3`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 27; audit.json, job whole-29.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_29_is_excluded : sudoku16_xor_84_normalized_case 27 := by sorry
