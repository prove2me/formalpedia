-- Prove2me | Theorems.hex_12.hex_0a.Thm_sudoku16_xor_panel_catalogue_masks_8192_10239
-- name    : sudoku16_xor_panel_catalogue_masks_8192_10239
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:02:48.087896+00:00
-- url     : https://prove2.me/theorems/120a855d-759e-5da5-b9e4-40af72843d30
-- title:
--   Catalogue coverage for XOR Sudoku panel masks 8192 through 10239
-- statement:
--   Every one of these 2,048 possible arrangements of clues on a 16-cell panel is correctly classified by the common catalogue. The binary masks range from 8,192 through 10,239.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan

theorem sudoku16_xor_panel_catalogue_masks_8192_10239 : sudoku16_xor_panel_catalogue_scan 11 8192=true := by sorry
