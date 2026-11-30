-- Prove2me | Theorems.hex_0b.hex_34.Thm_TunnellMap_Examples41_fullTrace_s3_41
-- name    : TunnellMap.Examples41.fullTrace_s3_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:42:15.477326+00:00
-- url     : https://prove2.me/theorems/0b34fd5a-e09d-46f1-8ff5-5263d7c48eaf
-- title:
--   Examples41: full Trace s3 41
-- statement:
--   **The complete generated preference row of `s3`.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L66-L75
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L66-L75

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.fullTrace_s3_41 :
    fullTrace s3 (framesExec squarefree41 s3) =
      [⟨key41 5 1 (-1) (-1), ⟨0, -3, 4⟩, 1⟩,
       ⟨key41 5 1 1 (-1), ⟨-4, 3, 0⟩, -1⟩,
       ⟨key41 20 1 (-4) (-1), ⟨0, -3, -4⟩, -1⟩,
       ⟨key41 20 1 4 (-1), ⟨-4, -3, 0⟩, -1⟩] := by sorry
