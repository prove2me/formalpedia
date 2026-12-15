-- Prove2me | Theorems.hex_05.hex_cc.Thm_sudoku16_xor_weight55_within_panel_occupied_pairs_determine_catalogue
-- name    : sudoku16_xor_weight55_within_panel_occupied_pairs_determine_catalogue
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:10:29.676756+00:00
-- url     : https://prove2.me/theorems/05cc7d7f-e907-5563-844d-bc6628262650
-- title:
--   Within-panel co-occurrence of occupied cells characterizes the exterior catalogue
-- statement:
--   An exterior model belongs to the 397-row catalogue exactly when each pair of its occupied cells lying in the same exterior panel occurs together in some catalogue row. Repetition of the same cell is allowed. Different pairs may use different rows.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_36.hex_a6.Def_sudoku16_xor_weight55_exterior_cell_exclusions

theorem sudoku16_xor_weight55_within_panel_occupied_pairs_determine_catalogue : ∀ a : Nat → Bool, Weight55Exterior.Model a → ((∀ (p : Fin 14) (j k : Fin 16), a (Weight55Panels.index (ExteriorPairJoin.panel p) j.val) = true → a (Weight55Panels.index (ExteriorPairJoin.panel p) k.val) = true → ∃ t : Fin 397, Weight55Exterior.layout t (Weight55Panels.index (ExteriorPairJoin.panel p) j.val) = true ∧ Weight55Exterior.layout t (Weight55Panels.index (ExteriorPairJoin.panel p) k.val) = true) ↔ ∃ t : Fin 397, Weight55Exterior.Agrees a t) := by sorry
