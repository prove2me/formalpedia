-- Prove2me | Theorems.hex_29.hex_1d.Thm_SquareMaximality_ClosedWalk_tsum_evenClosedWordTerm
-- name    : SquareMaximality.ClosedWalk.tsum_evenClosedWordTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:15:10.686619+00:00
-- url     : https://prove2.me/theorems/291dd960-a639-5ce3-9c4c-fee102e62317
-- title:
--   Closed Walk: tsum even Closed Word Term
-- statement:
--   Exact evaluation of the square-lattice closed-walk entropy series.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L607-L629
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L607-L629

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology

theorem SquareMaximality.ClosedWalk.tsum_evenClosedWordTerm :
    (∑' n : ℕ, Boundary.evenClosedWordTerm n) =
      Real.log 4 - squareLatticeEntropy := by sorry
