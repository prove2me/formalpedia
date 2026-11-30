-- Prove2me | Theorems.hex_08.hex_13.Thm_TunnellMap_Examples41_fibre_direct_41_set
-- name    : TunnellMap.Examples41.fibre_direct_41_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:45:11.989145+00:00
-- url     : https://prove2.me/theorems/0813f2a3-71e5-54ac-af25-9bed90d20c90
-- title:
--   Examples41: fibre direct 41 set
-- statement:
--   The direct fibre as a literal set equality.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L97-L101
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L97-L101

import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000

theorem TunnellMap.Examples41.fibre_direct_41_set :
    {p : BRep 41 | paperTunnellMapExec pos41 squarefree41 t1 p = targetDirect41} =
      {sourceDirect41a, sourceDirect41b} := by sorry
