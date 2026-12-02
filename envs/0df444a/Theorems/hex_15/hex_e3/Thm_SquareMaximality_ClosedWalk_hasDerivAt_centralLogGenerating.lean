-- Prove2me | Theorems.hex_15.hex_e3.Thm_SquareMaximality_ClosedWalk_hasDerivAt_centralLogGenerating
-- name    : SquareMaximality.ClosedWalk.hasDerivAt_centralLogGenerating
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:50.521958+00:00
-- url     : https://prove2.me/theorems/15e337d0-888f-5140-8985-abd4c959303d
-- title:
--   Closed Walk: has Deriv At central Log Generating
-- statement:
--   Termwise differentiation of the logarithmic generating series throughout
--   the open unit interval.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L275-L298
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L275-L298

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
set_option autoImplicit true
open SquareMaximality
open SquareMaximality.ClosedWalk
open Filter Finset
open scoped Topology

theorem SquareMaximality.ClosedWalk.hasDerivAt_centralLogGenerating {t : ℝ} (ht : |t| < 1) :
    HasDerivAt centralLogGenerating
      (∑' n : ℕ, centralRatio (n + 1) * t ^ n) t := by sorry
