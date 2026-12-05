-- Prove2me | Theorems.hex_1e.hex_2f.Thm_Helfgott_numerics_book_cell5
-- name    : Helfgott.numerics_book_cell5
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T12:46:33.63774+00:00
-- url     : https://prove2.me/theorems/1e2f3eb5-ac69-556e-b9ea-417ce5ceb1a6
-- title:
--   Book-level numerical certificate, cell 5
-- statement:
--   ## Numerical certificate for the book-level functional
--
--   On this interval, the assembly functional with the book-normalisation closed forms (`Mexprbook`, literal Euler constant) admits an admissible truncation level `r₂` with `Mexprbook x r₂ ≤ 1.007`. The witness is the fixed sample point of the external certificate, and the verification is the same interval arithmetic as the repository cells of `NumericsCells.lean`, with the upper bound `exp γ ≤ 1.7882` replaced by the direct numerical bound for the literal constant.
-- source:
--   calr3/ternary-goldbach MinorArcs/NumericsCells.lean, cell5 (book normalisation).

import Definitions.hex_a1.hex_c5.Def_Helfgott_NumericsGoalBook
import Mathlib

namespace Helfgott

theorem numerics_book_cell5 (x : ℝ) (hx1 : (49000000000000000000000000000000 : ℝ) ≤ x) (hx2 : x ≤ (490000000000000000000000000000000000 : ℝ)) :
    NumericsGoalBook x := by sorry

end Helfgott
