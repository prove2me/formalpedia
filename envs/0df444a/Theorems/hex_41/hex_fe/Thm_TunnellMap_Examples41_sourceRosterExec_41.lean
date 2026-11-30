-- Prove2me | Theorems.hex_41.hex_fe.Thm_TunnellMap_Examples41_sourceRosterExec_41
-- name    : TunnellMap.Examples41.sourceRosterExec_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:23:37.683761+00:00
-- url     : https://prove2.me/theorems/41fe9942-458c-5cd7-a0a4-826e5c2ca059
-- title:
--   Examples41: source Roster Exec 41
-- statement:
--   **The executable residual source roster at `n = 41`.**  Recomputed by the
--   kernel from the arithmetic enumeration, in the manuscript's canonical order.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L108-L109
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L108-L109

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.sourceRosterExec_41 : sourceRosterExec 41 = [s1, s2, s3, s4] := by sorry
