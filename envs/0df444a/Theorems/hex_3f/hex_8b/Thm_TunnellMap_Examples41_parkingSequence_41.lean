-- Prove2me | Theorems.hex_3f.hex_8b.Thm_TunnellMap_Examples41_parkingSequence_41
-- name    : TunnellMap.Examples41.parkingSequence_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:40:38.676164+00:00
-- url     : https://prove2.me/theorems/3f8bb39c-c434-5679-ad4b-20c6d9fdc2b0
-- title:
--   Examples41: parking Sequence 41
-- statement:
--   **The sorted parking sequence:** `(1, 1, 1, 3)`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L183-L187
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L183-L187

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.parkingSequence_41 :
    List.insertionSort (· ≤ ·) ((sourceRosterExec 41).map proposalCount41) =
      [1, 1, 1, 3] := by sorry
