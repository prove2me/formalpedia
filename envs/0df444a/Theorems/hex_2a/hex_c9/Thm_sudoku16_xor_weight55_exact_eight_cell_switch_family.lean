-- Prove2me | Theorems.hex_2a.hex_c9.Thm_sudoku16_xor_weight55_exact_eight_cell_switch_family
-- name    : sudoku16_xor_weight55_exact_eight_cell_switch_family
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:46:17.301336+00:00
-- url     : https://prove2.me/theorems/2ac9980e-db1b-5493-84b0-77a74649a463
-- title:
--   The 48 switch choices give distinct, realized exterior layouts
-- statement:
--   For each ordered pair of panel labels there are two binary switches and a third when the labels agree. Every generated exterior mask is a distinct catalogue entry and is realized under the exterior clauses with exactly those words on panels 1 and 6.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_33.hex_89.Def_sudoku16_xor_weight55_eight_cell_switch_family

theorem sudoku16_xor_weight55_exact_eight_cell_switch_family : (∀ (i j : Fin 3) (s : Fin (Weight55Switch.choices i j)),
  Weight55Exterior.board (Weight55Switch.entry i j s).val = Weight55Switch.layoutMask i j s ∧
  ∃ a : Nat → Bool, Weight55Exterior.Model a ∧ Weight55Switch.Anchored a ∧
    Weight55Exterior.Agrees a (Weight55Switch.entry i j s) ∧
    Weight55Panels.Matches a 1 (([0x81c2, 0x8342, 0xc142] : List Nat)[i.val]!) ∧
    Weight55Panels.Matches a 6 (([0x81c2, 0x8342, 0xc142] : List Nat)[j.val]!)) ∧
(∀ (i j : Fin 3) (s : Fin (Weight55Switch.choices i j))
   (u v : Fin 3) (r : Fin (Weight55Switch.choices u v)),
   Weight55Switch.layoutMask i j s = Weight55Switch.layoutMask u v r →
   i = u ∧ j = v ∧ s.val = r.val) := by sorry
