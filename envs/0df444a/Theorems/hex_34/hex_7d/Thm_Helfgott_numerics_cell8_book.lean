-- Prove2me | Theorems.hex_34.hex_7d.Thm_Helfgott_numerics_cell8_book
-- name    : Helfgott.numerics_cell8_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T08:58:38.057143+00:00
-- url     : https://prove2.me/theorems/347d3954-26d9-5b94-95ed-9d648323e165
-- title:
--   Numerical certificate cell 8 (book normalisation)
-- statement:
--   ## Numerical certificate cell 8 of the repaired minor-arc bound
--
--   The finite cell decomposition of `numerics_M` (calr3/ternary-goldbach, `MinorArcs/NumericsCells.lean`) covers $x$ in the interval $[490000000000000000000000000000000000000000000000000000000000,\ 490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]$. In this range an explicit $r_2$ satisfies the range conditions and $\mathrm{Mexpr}(x,r_2)\le 1.007$. The external proof is a finite `norm_num` computation with explicit Taylor bounds on `Real.log`.
--
--   This node is one cell of the top-level statement `Helfgott.numerics_M_book`; the full claim follows by resolving all nine cells together with the asymptotic cell.
-- source:
--   calr3/ternary-goldbach MinorArcs/NumericsCells.lean: cell8.

import Definitions.hex_08.hex_1b.Def_Helfgott_NumericsCore
import Mathlib

namespace Helfgott

theorem numerics_cell8_book (x : ℝ) (hx1 : (490000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ x) (hx2 : x ≤ (490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    NumericsGoal x := by sorry

end Helfgott
