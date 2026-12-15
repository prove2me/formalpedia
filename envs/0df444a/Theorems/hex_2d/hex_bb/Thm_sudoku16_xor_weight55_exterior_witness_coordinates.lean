-- Prove2me | Theorems.hex_2d.hex_bb.Thm_sudoku16_xor_weight55_exterior_witness_coordinates
-- name    : sudoku16_xor_weight55_exterior_witness_coordinates
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:54:59.509466+00:00
-- url     : https://prove2.me/theorems/2dbbc814-4798-5362-b401-36de35b40c64
-- title:
--   Coordinates of the 397 exterior witnesses
-- statement:
--   Each column assignment agrees with its catalogue blocker and matches the displayed board in all 256 cell coordinates.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_f3.hex_06.Def_sudoku16_xor_weight55_exterior_witness_columns

theorem sudoku16_xor_weight55_exterior_witness_coordinates : ∀ t : Fin 397, Weight55Exterior.Agrees (Weight55Exterior.witness t) t ∧ (∀ i : Fin 256, Weight55Exterior.witness t i.val = Weight55Exterior.layout t i.val) := by sorry
