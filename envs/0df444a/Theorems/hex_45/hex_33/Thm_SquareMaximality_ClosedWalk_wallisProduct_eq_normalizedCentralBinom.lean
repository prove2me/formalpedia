-- Prove2me | Theorems.hex_45.hex_33.Thm_SquareMaximality_ClosedWalk_wallisProduct_eq_normalizedCentralBinom
-- name    : SquareMaximality.ClosedWalk.wallisProduct_eq_normalizedCentralBinom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:13:42.373309+00:00
-- url     : https://prove2.me/theorems/4533f2d2-5927-55da-a025-06e5042db17e
-- title:
--   Closed Walk: wallis Product eq normalized Central Binom
-- statement:
--   The Closed Walk construction uses the wallis Product eq normalized Central Binom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L120-L127
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L120-L127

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

theorem SquareMaximality.ClosedWalk.wallisProduct_eq_normalizedCentralBinom (n : ℕ) :
    (∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1) / (2 * i + 2)) =
      normalizedCentralBinom n := by sorry
