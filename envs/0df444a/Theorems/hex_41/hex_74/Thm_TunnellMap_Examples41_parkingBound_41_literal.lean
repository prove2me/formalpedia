-- Prove2me | Theorems.hex_41.hex_74.Thm_TunnellMap_Examples41_parkingBound_41_literal
-- name    : TunnellMap.Examples41.parkingBound_41_literal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:41:05.05016+00:00
-- url     : https://prove2.me/theorems/4174cb4e-ae80-5b9c-8b6c-735c46d0c9c2
-- title:
--   Examples41: parking Bound 41 literal
-- statement:
--   The bound is literally `6 ≤ 10`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L203-L209
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L203-L209

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.parkingBound_41_literal :
    ((sourceRosterExec 41).map proposalCount41).sum = 6 ∧
      (sourceRosterExec 41).length * ((sourceRosterExec 41).length + 1) / 2 = 10 ∧
      (6 : ℕ) ≤ 10 := by sorry
