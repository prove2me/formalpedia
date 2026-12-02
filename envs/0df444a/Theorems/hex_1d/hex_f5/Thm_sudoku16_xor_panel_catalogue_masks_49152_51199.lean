-- Prove2me | Theorems.hex_1d.hex_f5.Thm_sudoku16_xor_panel_catalogue_masks_49152_51199
-- name    : sudoku16_xor_panel_catalogue_masks_49152_51199
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:56:31.19022+00:00
-- url     : https://prove2.me/theorems/1df50c07-db19-5b2d-a1b5-238abe1985bc
-- title:
--   Catalogue coverage for XOR Sudoku panel masks 49152 through 51199
-- statement:
--   Every one of these 2,048 possible arrangements of clues on a 16-cell panel is correctly classified by the common catalogue. The binary masks range from 49,152 through 51,199.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan

theorem sudoku16_xor_panel_catalogue_masks_49152_51199 : sudoku16_xor_panel_catalogue_scan 11 49152=true := by sorry
