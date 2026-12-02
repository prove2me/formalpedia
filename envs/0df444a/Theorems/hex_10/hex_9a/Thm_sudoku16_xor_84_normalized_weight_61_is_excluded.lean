-- Prove2me | Theorems.hex_10.hex_9a.Thm_sudoku16_xor_84_normalized_weight_61_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_61_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:31.560695+00:00
-- url     : https://prove2.me/theorems/109a3250-02ad-552e-ba86-1982313b87fb
-- title:
--   84-clue XOR Sudoku case 57 — weight 61
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 57. The sixteen panel sizes, in normalized order, are 7, 5, 5, 5, 5, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 57 of the finite classification. Its computational audit entry is `whole-61`, with 199,903 initial clauses and 532,743 independently replayed deductions. Input SHA-256 `c11084300c8da5ad4155b6399ed833569e38b0e69e474dc63d682cdaabac085f`. Proof stream SHA-256 `9313a8f65411107c49f228b0bd369fad4cac5babf513aceb9f74aa4a02f192d0`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 57; audit.json, job whole-61.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_61_is_excluded : sudoku16_xor_84_normalized_case 57 := by sorry
