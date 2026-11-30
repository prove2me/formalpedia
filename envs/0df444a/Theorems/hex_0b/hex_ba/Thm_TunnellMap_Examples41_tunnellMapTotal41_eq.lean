-- Prove2me | Theorems.hex_0b.hex_ba.Thm_TunnellMap_Examples41_tunnellMapTotal41_eq
-- name    : TunnellMap.Examples41.tunnellMapTotal41_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:03:27.630305+00:00
-- url     : https://prove2.me/theorems/0bbaaf42-a0f3-520d-9f77-0eee3721bd85
-- title:
--   Examples41: tunnell Map Total41 eq
-- statement:
--   The public map agrees with the fallback version used by the `n = 41`
--   certificate.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L36-L38
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L36-L38

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA

theorem TunnellMap.Examples41.tunnellMapTotal41_eq (p : BRep 41) :
    tunnellMapTotal41 p = paperTunnellMapExec pos41 squarefree41 t1 p := by sorry
