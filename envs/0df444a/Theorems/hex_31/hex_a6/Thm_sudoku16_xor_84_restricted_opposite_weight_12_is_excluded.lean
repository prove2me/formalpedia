-- Prove2me | Theorems.hex_31.hex_a6.Thm_sudoku16_xor_84_restricted_opposite_weight_12_is_excluded
-- name    : sudoku16_xor_84_restricted_opposite_weight_12_is_excluded
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:31.924963+00:00
-- url     : https://prove2.me/theorems/31a6a15f-cbc7-5b44-b0f4-09bfdc8023d2
-- title:
--   84-clue XOR Sudoku case 60 — weight 12 with the remaining opposite-panel condition
-- statement:
--   Let a selection of 84 cells in the fixed 16 by 16 XOR Sudoku be normalized as in case 60. The first panel partition has normalized weight 12. The opposite partition belongs to an orbit of stage at least one. Any such selection meeting all 1,504 elementary changes belongs to the published residual list up to the allowed symmetries. This is case 60 of the finite classification. Its computational audit entry is `restricted-12`, with 205,228 initial clauses and 2,203,376 independently replayed deductions. Input SHA-256 `ad160d0bf1e3537272b4423ae1775ee1b168d8f726cfa152767cc15dd2f79b8e`. Proof stream SHA-256 `41ebd4e60ae0eb9034527214362f2b5ce1875f32a0d52f76782e091c322aedf5`. A complete Lean proof of this geometric statement closes the branch.
-- source:
--   https://prove2.me/theorems/07828c02-240c-5b4d-b74f-758b0ab90b90, normalized physical case 60; audit.json, job restricted-12.

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case

theorem sudoku16_xor_84_restricted_opposite_weight_12_is_excluded : sudoku16_xor_84_normalized_case 60 := by sorry
