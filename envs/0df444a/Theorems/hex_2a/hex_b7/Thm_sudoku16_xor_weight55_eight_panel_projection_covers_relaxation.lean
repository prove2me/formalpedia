-- Prove2me | Theorems.hex_2a.hex_b7.Thm_sudoku16_xor_weight55_eight_panel_projection_covers_relaxation
-- name    : sudoku16_xor_weight55_eight_panel_projection_covers_relaxation
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:34:45.849952+00:00
-- url     : https://prove2.me/theorems/2ab7e938-48f5-5031-a1af-505b2076d3ae
-- title:
--   Coverage of the 397 exterior signatures on eight panels
-- statement:
--   Every model of the exterior relaxation matches at least one of the 397 catalogue entries on the 128 cells of panels 0, 1, 4, 6, 7, 9, 10 and 13.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_9e.hex_39.Def_sudoku16_xor_weight55_exterior_panel_keys

theorem sudoku16_xor_weight55_eight_panel_projection_covers_relaxation : ∀ a : Nat → Bool, Weight55Exterior.Model a → ∃ t : Fin 397, ExteriorKeys.Matches a t := by sorry
