-- Prove2me | Theorems.hex_1b.hex_d3.Thm_Csg_outcome_col_sum
-- name    : Csg.outcome_col_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T21:55:31.060977+00:00
-- url     : https://prove2.me/theorems/1bd33baf-6d28-459c-a664-258964f9b36b
-- title:
--   Csg: outcome col sum
-- statement:
--   Symmetric counterpart of `outcome_row_sum`, for a fixed column action.
--
--   Source: https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/RockPaperScissors.lean#L132-L135
-- source:
--   https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/RockPaperScissors.lean#L132-L135

import Definitions.hex_d8.hex_e2.Def_Csg_BoundedReachability
import Definitions.hex_02.hex_38.Def_Csg_MatchingPennies
import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
set_option autoImplicit true
open Csg

theorem Csg.outcome_col_sum (a2 : RPSAction) (v : RPSState → ℝ) :
    v (outcome .rock a2) + v (outcome .paper a2) + v (outcome .scissors a2) =
      v .win1 + v .win2 + v .draw := by sorry
