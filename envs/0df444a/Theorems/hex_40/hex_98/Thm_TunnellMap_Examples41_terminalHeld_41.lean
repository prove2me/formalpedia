-- Prove2me | Theorems.hex_40.hex_98.Thm_TunnellMap_Examples41_terminalHeld_41
-- name    : TunnellMap.Examples41.terminalHeld_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:57:55.097068+00:00
-- url     : https://prove2.me/theorems/40983f64-e406-5040-a1cc-dfe5102329a4
-- title:
--   Examples41: terminal Held 41
-- statement:
--   **The terminal held table of the `n = 41` run.**  Each residual target
--   lift is held by one source, together with the winning key and sign.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L55-L65
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L55-L65

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.terminalHeld_41 :
    (terminalRunExec (framesExec squarefree41)).held ⟨-4, -3, 0⟩ =
        some (s1, ⟨key41 5 1 (-1) (-1), ⟨-4, -3, 0⟩, -1⟩) ∧
      (terminalRunExec (framesExec squarefree41)).held ⟨-4, 3, 0⟩ =
        some (s2, ⟨key41 20 1 (-4) 1, ⟨-4, 3, 0⟩, -1⟩) ∧
      (terminalRunExec (framesExec squarefree41)).held ⟨0, -3, -4⟩ =
        some (s4, ⟨key41 5 1 (-1) 1, ⟨0, -3, -4⟩, 1⟩) ∧
      (terminalRunExec (framesExec squarefree41)).held ⟨0, -3, 4⟩ =
        some (s3, ⟨key41 5 1 (-1) (-1), ⟨0, -3, 4⟩, 1⟩) := by sorry
