-- Prove2me | Theorems.hex_04.hex_85.Thm_sudoku16_xor_84_normalized_weight_44_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_44_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:27.531477+00:00
-- url     : https://prove2.me/theorems/0485915d-1eda-59bb-9a73-e2f3bd56005c
-- title:
--   84-clue XOR Sudoku case 41 — weight 44
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 41. The sixteen panel sizes, in normalized order, are 6, 5, 5, 5, 6, 5, 5, 5, 5, 5, 6, 5, 5, 5, 5, 6. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 41 of the finite classification. Its computational audit entry is `whole-44`, with 197,031 initial clauses and 627,024 independently replayed deductions. Input SHA-256 `0ba686382ee20cda66cc4da3653410fad8a61e15b3d357fffcf3961f2c19d8b8`. Proof stream SHA-256 `1476fbfefab986c83aa89b4b570188be674b49d2d538019895f08c42f1e628b8`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 41; audit.json, job whole-44.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_44_is_excluded : sudoku16_xor_84_normalized_case 41 := by sorry
