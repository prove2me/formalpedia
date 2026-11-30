-- Prove2me | Theorems.hex_09.hex_9b.Thm_TunnellMap_Examples41_fullTrace_s4_41
-- name    : TunnellMap.Examples41.fullTrace_s4_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:40:44.132693+00:00
-- url     : https://prove2.me/theorems/099b55d1-e0c4-5dd8-985c-28dc68098a4f
-- title:
--   Examples41: full Trace s4 41
-- statement:
--   **The complete generated preference row of `s4`.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L78-L87
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L78-L87

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.fullTrace_s4_41 :
    fullTrace s4 (framesExec squarefree41 s4) =
      [⟨key41 5 1 (-1) 1, ⟨0, -3, -4⟩, 1⟩,
       ⟨key41 5 1 1 1, ⟨-4, 3, 0⟩, -1⟩,
       ⟨key41 20 1 (-4) 1, ⟨0, -3, 4⟩, -1⟩,
       ⟨key41 20 1 4 1, ⟨-4, -3, 0⟩, -1⟩] := by sorry
