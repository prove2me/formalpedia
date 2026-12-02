-- Prove2me | Theorems.hex_03.hex_f7.Thm_sudoku16_xor_84_normalized_weight_10_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_10_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:15.785451+00:00
-- url     : https://prove2.me/theorems/03f77e89-a13b-5104-9d25-5af3fb3999a9
-- title:
--   84-clue XOR Sudoku case 10 — weight 10
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 10. The sixteen panel sizes, in normalized order, are 6, 6, 5, 5, 6, 5, 5, 5, 5, 5, 5, 6, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 10 of the finite classification. Its computational audit entry is `whole-10`, with 197,031 initial clauses and 649,134 independently replayed deductions. Input SHA-256 `ad69ad7b1a3160e98902bbed209aab7219e95dde97b4ebc5f2809bceff671eab`. Proof stream SHA-256 `ec620a428491bd3894de124b85d02fa0113e44660a81edff462993017f2b853d`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 10; audit.json, job whole-10.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_10_is_excluded : sudoku16_xor_84_normalized_case 10 := by sorry
