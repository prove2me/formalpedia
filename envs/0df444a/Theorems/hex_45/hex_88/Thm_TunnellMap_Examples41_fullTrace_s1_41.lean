-- Prove2me | Theorems.hex_45.hex_88.Thm_TunnellMap_Examples41_fullTrace_s1_41
-- name    : TunnellMap.Examples41.fullTrace_s1_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:43:18.864473+00:00
-- url     : https://prove2.me/theorems/458830de-f275-417a-8e4d-186ead41195a
-- title:
--   Examples41: full Trace s1 41
-- statement:
--   **The complete generated preference row of `s1`.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L42-L51
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L42-L51

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.fullTrace_s1_41 :
    fullTrace s1 (framesExec squarefree41 s1) =
      [⟨key41 5 1 (-1) (-1), ⟨-4, -3, 0⟩, -1⟩,
       ⟨key41 5 1 1 (-1), ⟨0, -3, -4⟩, -1⟩,
       ⟨key41 20 1 (-4) (-1), ⟨-4, 3, 0⟩, -1⟩,
       ⟨key41 20 1 4 (-1), ⟨0, -3, 4⟩, 1⟩] := by sorry
