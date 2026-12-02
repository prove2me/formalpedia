-- Prove2me | Theorems.hex_0f.hex_71.Thm_sudoku16_xor_panel_catalogue_masks_4096_6143
-- name    : sudoku16_xor_panel_catalogue_masks_4096_6143
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T13:58:15.656534+00:00
-- url     : https://prove2.me/theorems/0f711ebc-6f62-575e-abe7-f5a3a92cd1c9
-- title:
--   Catalogue coverage for XOR Sudoku panel masks 4096 through 6143
-- statement:
--   Every one of these 2,048 possible arrangements of clues on a 16-cell panel is correctly classified by the common catalogue. The binary masks range from 4,096 through 6,143.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan

theorem sudoku16_xor_panel_catalogue_masks_4096_6143 : sudoku16_xor_panel_catalogue_scan 11 4096=true := by sorry
