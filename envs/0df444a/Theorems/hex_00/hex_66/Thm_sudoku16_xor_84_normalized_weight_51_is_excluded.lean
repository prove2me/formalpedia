-- Prove2me | Theorems.hex_00.hex_66.Thm_sudoku16_xor_84_normalized_weight_51_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_51_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:30.547189+00:00
-- url     : https://prove2.me/theorems/006645bc-3776-5d63-a8e8-99f2ddbcba4b
-- title:
--   84-clue XOR Sudoku case 48 — weight 51
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 48. The sixteen panel sizes, in normalized order, are 6, 5, 5, 5, 5, 6, 5, 5, 5, 5, 7, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 48 of the finite classification. Its computational audit entry is `whole-51`, with 198,467 initial clauses and 539,269 independently replayed deductions. Input SHA-256 `f9802c8836f2f7a3fc59c9ccca3f293e4e92932a45fb81c06287e49c1fc25d14`. Proof stream SHA-256 `a4d04d1e0cad028a6179382c2a3e7841a521c10246f73095c0636c8549704306`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 48; audit.json, job whole-51.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_51_is_excluded : sudoku16_xor_84_normalized_case 48 := by sorry
