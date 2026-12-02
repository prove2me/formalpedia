-- Prove2me | Theorems.hex_1f.hex_af.Thm_sudoku16_xor_grid_has_a_defining_set_of_89_clues
-- name    : sudoku16_xor_grid_has_a_defining_set_of_89_clues
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T16:33:44.954162+00:00
-- url     : https://prove2.me/theorems/1faf25aa-246b-5e9f-a59d-c793ef73357a
-- title:
--   A set of 89 clues uniquely determines the 16-by-16 XOR Sudoku grid
-- statement:
--   The explicit 16-by-16 Sudoku grid with entry $(a\oplus d,b\oplus c)$ has a set of 89 entries which forces its entire solution. Here $(a,b)$ denotes the row and $(c,d)$ denotes the column, with coordinates from zero to three. Every row, column, and four-by-four box contains the sixteen symbols exactly once. The result gives an upper bound on the minimum for this particular grid.
--
--   Here is the puzzle, with hexadecimal symbols 0–F and a period for each unfilled cell.
--
--   ```text
--   ..8.1.9....E37..
--   .5.D0.....B...A.
--   ...E.7.F04..1.9.
--   3.B..6...5.....C
--   4....1D..2.....B
--   ...9...873...2E.
--   .2..7.....C85...
--   ..FB6..A..D..0..
--   .C..9..5A.....3.
--   ..1..C.....7.E.6
--   A.....3.8.04.D..
--   .F.7..2.9D..8...
--   C..0..5..A6.F...
--   .95..84.F......2
--   E.6..B.3.......1
--   ....E...D..1.84.
--   ```
-- source:
--   Companion upper bound to https://prove2.me/theorems/7c20469e-4960-51aa-9261-65af5041cace

import Mathlib.Data.Finset.Card

theorem sudoku16_xor_grid_has_a_defining_set_of_89_clues :
    let place := fun (h j : Nat) =>
      let t := h%16
      if h<16 then 16*t+j else if h<32 then 16*j+t else 16*(4*(t/4)+j/4)+4*(t%4)+j%4
    let grid := fun (p : Nat) => 4*(p/64 ^^^ p%4)+(p/16%4 ^^^ p/4%4)
    ∃ clues : Finset Nat, clues.card = 89 ∧ (∀ p ∈ clues, p < 256) ∧
      (∀ h < 48, ∀ v < 16, ∃! j : Fin 16, grid (place h j.val) = v) ∧
      ∀ g : Nat → Nat, (∀ p < 256, g p < 16) →
        (∀ h < 48, ∀ v < 16, ∃! j : Fin 16, g (place h j.val) = v) →
        (∀ p ∈ clues, g p = grid p) → ∀ p < 256, g p = grid p := by sorry
