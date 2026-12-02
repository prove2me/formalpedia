-- Prove2me | Theorems.hex_42.hex_5e.Thm_sudoku16_xor_84_normalized_weight_50_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_50_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:29.364418+00:00
-- url     : https://prove2.me/theorems/425e022e-7021-5f86-bb5e-762afdaca14c
-- title:
--   84-clue XOR Sudoku case 47 — weight 50
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 47. The sixteen panel sizes, in normalized order, are 6, 5, 5, 5, 5, 6, 5, 5, 5, 5, 6, 5, 5, 5, 5, 6. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 47 of the finite classification. Its computational audit entry is `whole-50`, with 197,031 initial clauses and 526,081 independently replayed deductions. Input SHA-256 `1c34e163f8a9a1dda3d043555c34b0d9bfd044651657f801ea703dba860f0618`. Proof stream SHA-256 `e978f1930ccf663cb2ddfc7bb7e62478f5802cff30799a6e8ad2190ab4b2d712`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 47; audit.json, job whole-50.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_50_is_excluded : sudoku16_xor_84_normalized_case 47 := by sorry
