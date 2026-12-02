-- Prove2me | Theorems.hex_22.hex_91.Thm_sudoku16_xor_84_weight_56_opposite_orientation_1_is_excluded
-- name    : sudoku16_xor_84_weight_56_opposite_orientation_1_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:34.355975+00:00
-- url     : https://prove2.me/theorems/2291a7fb-4158-53c1-9a80-ff5f8de32628
-- title:
--   84-clue XOR Sudoku case 64 — weight 56, opposite orientation 1
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 64. The first partition has normalized weight 56. In the opposite partition, the six-clue panels occupy exactly mask number 1 in the published list of eight masks, with five clues in every other panel. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 64 of the finite classification. Its computational audit entry is `transversal-1`, with 30,891 initial clauses and 769,012 independently replayed deductions. Input SHA-256 `b3a672b7581878ae8a364fd4e95850626d4f62c215761f51c63bc3d9746d2b2b`. Proof stream SHA-256 `503233fd9272dc19c48bac1cabd7f8c1cd61cd4c3d674ceb87596500ef73e071`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 64; audit.json, job transversal-1.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_weight_56_opposite_orientation_1_is_excluded : sudoku16_xor_84_normalized_case 64 := by sorry
