-- Prove2me | Theorems.hex_00.hex_c7.Thm_SquareMaximality_ClosedWalk_summable_boundaryCentralCoeff
-- name    : SquareMaximality.ClosedWalk.summable_boundaryCentralCoeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:25.032016+00:00
-- url     : https://prove2.me/theorems/00c77f2d-fb62-59c2-87db-a5786fcd9c88
-- title:
--   Closed Walk: summable boundary Central Coeff
-- statement:
--   Absolute convergence of the central-binomial logarithmic series at its
--   radius of convergence.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L169-L175
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Series.lean#L169-L175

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

theorem SquareMaximality.ClosedWalk.summable_boundaryCentralCoeff : Summable boundaryCentralCoeff := by sorry
