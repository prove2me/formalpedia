-- Prove2me | Theorems.hex_39.hex_98.Thm_SquareMaximality_ClosedWalk_sineLogTerm_integrable_restrict
-- name    : SquareMaximality.ClosedWalk.sineLogTerm_integrable_restrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:13:59.566267+00:00
-- url     : https://prove2.me/theorems/3998034b-5e77-5394-bdb3-59123f8d51bb
-- title:
--   Closed Walk: sine Log Term integrable restrict
-- statement:
--   The Closed Walk construction uses the sine Log Term integrable restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L191-L195
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/EntropySeries.lean#L191-L195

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

theorem SquareMaximality.ClosedWalk.sineLogTerm_integrable_restrict (n : ℕ) :
    Integrable (sineLogTerm n)
      (volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))) := by sorry
