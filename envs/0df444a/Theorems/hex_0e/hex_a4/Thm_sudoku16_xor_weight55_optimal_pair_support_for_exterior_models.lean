-- Prove2me | Theorems.hex_0e.hex_a4.Thm_sudoku16_xor_weight55_optimal_pair_support_for_exterior_models
-- name    : sudoku16_xor_weight55_optimal_pair_support_for_exterior_models
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:30:03.228461+00:00
-- url     : https://prove2.me/theorems/0ea4c449-df6a-5bf3-b344-9dc0d4571ad8
-- title:
--   The 33 optimal two-panel observations occur in the residual catalogue
-- statement:
--   For every exterior model missing at least one of the eight branch cells, each of the 33 selected pairs of panel words occurs together in some residual catalogue row. Different pairs may use different witnessing rows.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_06.hex_5b.Def_sudoku16_xor_weight55_minimum_residual_pair_presentation

theorem sudoku16_xor_weight55_optimal_pair_support_for_exterior_models : ∀ a : Nat → Bool, Weight55Exterior.Model a → ¬ Weight55Switch.Anchored a → ∀ e ∈ ResidualPairMinimum.selected, ResidualPairMinimum.Supports (ExteriorPairJoin.words a) e := by sorry
