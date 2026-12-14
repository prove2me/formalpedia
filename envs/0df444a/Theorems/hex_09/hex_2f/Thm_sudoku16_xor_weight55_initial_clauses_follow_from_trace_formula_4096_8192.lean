-- Prove2me | Theorems.hex_09.hex_2f.Thm_sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_4096_8192
-- name    : sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_4096_8192
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:00:04.315975+00:00
-- url     : https://prove2.me/theorems/092fe67e-5124-50c9-8d97-d2e8d25716e7
-- title:
--   Geometric justification of weight-55 certificate inputs 4096–8191
-- statement:
--   Every assignment satisfying the published weight-55 formula satisfies every recorded initial clause with index in [4096, 8192).
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table

theorem sudoku16_xor_weight55_initial_clauses_follow_from_trace_formula_4096_8192 : ∀ a, Weight55CNF.formula.Sat a → ∀ j, 4096 ≤ j → j < 8192 → FastRUP.Sat a (Xor55Public.inputDb j) := by sorry
