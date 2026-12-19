-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFinal.Cell626.graph_checked
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T07:51:32.45232+00:00
-- url     : https://prove2.me/submissions/40496e31-da3d-4af7-8c6d-1dc3202c3d6b

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_b1.hex_ce.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialFinal_LocalTrialCell626FinalV2
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFinal.Cell626
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem solution : graphCheck [] nodes [] = true := by
  decide +kernel
