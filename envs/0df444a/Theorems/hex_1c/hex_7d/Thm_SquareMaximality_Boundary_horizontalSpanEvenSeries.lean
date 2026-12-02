-- Prove2me | Theorems.hex_1c.hex_7d.Thm_SquareMaximality_Boundary_horizontalSpanEvenSeries
-- name    : SquareMaximality.Boundary.horizontalSpanEvenSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:40:25.50297+00:00
-- url     : https://prove2.me/theorems/1c7d362f-e044-5479-9468-b3be70a92661
-- title:
--   Boundary: horizontal Span Even Series
-- statement:
--   Infinite-series form of the horizontal span identity used in the boundary
--   determinant estimate.  Odd lengths vanish, so the index `a` enumerates the
--   positive even lengths `2(a+1)`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean#L115-L132
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean#L115-L132

import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.horizontalSpanEvenSeries :
    (∑' a : ℕ,
      ((∑ ω ∈ closedWords (2 * (a + 1)), (spanX ω + 1) : ℕ) : ℝ) /
        ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1)))) =
      Real.log (4 / (1 + Real.sqrt 2)) := by sorry
