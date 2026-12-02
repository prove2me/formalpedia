-- Prove2me | Theorems.hex_0a.hex_03.Thm_sudoku16_xor_84_normalized_weight_45_is_excluded
-- name    : sudoku16_xor_84_normalized_weight_45_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:27.88546+00:00
-- url     : https://prove2.me/theorems/0a039faa-b239-5c8b-b89a-aa17ee43264b
-- title:
--   84-clue XOR Sudoku case 42 — weight 45
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 42. The sixteen panel sizes, in normalized order, are 6, 5, 5, 5, 6, 5, 5, 5, 5, 5, 7, 5, 5, 5, 5, 5. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 42 of the finite classification. Its computational audit entry is `whole-45`, with 198,467 initial clauses and 665,711 independently replayed deductions. Input SHA-256 `2d9ba5cc3b0322ab39458018c346f3a52e4500005d5b12cde5266bbbdbb46f3e`. Proof stream SHA-256 `6da0058661ff521bc7c3bc7b4516f96d231a8b1f2a16e512aecb553eabe4302c`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 42; audit.json, job whole-45.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_normalized_weight_45_is_excluded : sudoku16_xor_84_normalized_case 42 := by sorry
