-- Prove2me | Theorems.hex_2e.hex_1c.Thm_sudoku16_xor_84_normalized_weight_52_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_52_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:30.718162+00:00
-- url     : https://prove2.me/theorems/2e1cb85e-16f9-52c1-8546-9bf80bb780ae
-- title:
--   84-clue XOR Sudoku case 49 — weight 52
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 49. The sixteen panel sizes, in normalized order, are 6, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 6, 5, 5, 6, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 49 of the finite classification. Its computational audit entry is `whole-52`, with 197,031 initial clauses and 3,983,837 independently replayed deductions. Input SHA-256 `44fba4fb7281dac643d424e788f94237ab7129f74ca93f6344e9a4224e849b3e`. Proof stream SHA-256 `13f74a0b29d553d4042df72a9f490cccd79e45b7c853a76274b6717c226be0f4`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 49; audit.json, job whole-52.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_52_is_excluded : sudoku16_xor_84_normalized_case 49 := by sorry
