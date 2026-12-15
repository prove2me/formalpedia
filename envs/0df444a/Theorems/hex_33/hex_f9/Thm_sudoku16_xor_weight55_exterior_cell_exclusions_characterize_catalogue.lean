-- Prove2me | Theorems.hex_33.hex_f9.Thm_sudoku16_xor_weight55_exterior_cell_exclusions_characterize_catalogue
-- name    : sudoku16_xor_weight55_exterior_cell_exclusions_characterize_catalogue
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:08:55.56447+00:00
-- url     : https://prove2.me/theorems/33f98b15-70c3-5774-938c-4f8a416cb636
-- title:
--   An occupied-cell test for exact weight-55 exterior catalogue agreement
-- statement:
--   For an exterior model, avoidance of the 227 listed local placements is equivalent to agreement on all 224 exterior cells with a single member of the 397-row catalogue.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_36.hex_a6.Def_sudoku16_xor_weight55_exterior_cell_exclusions

theorem sudoku16_xor_weight55_exterior_cell_exclusions_characterize_catalogue : ∀ a : Nat → Bool, Weight55Exterior.Model a → (ExteriorCellExclusions.Remaining a ↔ ∃ t : Fin 397, Weight55Exterior.Agrees a t) := by sorry
