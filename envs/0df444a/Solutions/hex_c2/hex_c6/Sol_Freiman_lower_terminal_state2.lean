-- Prove2me | solution 1 for Freiman.lower_terminal_state2
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:06:25.991966+00:00
-- url     : https://prove2.me/submissions/0492a185-677d-4e6d-9238-f474fd5723f2

import Definitions.hex_cd.hex_99.Def_Freiman_lowerCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push


import Theorems.hex_64.hex_52.Thm_Freiman_lowerEarlyTerminal_terminal_ready

open Freiman

theorem solution (t : ℝ) (p : LowerPair) (hs : lowerState t p) (hd : lowerEarlyDomain p) (h27 : ¬ lowerA p 27) (h34 : ¬ lowerA p 34)
    (he : lowerEnds (lowerNormalize p).1 [2]) : lowerEarlyGeometry p := by
  classical
  have h := lowerEarlyTerminal_terminal_ready t p hs hd h27 h34 1 he
  by_cases h40 : lowerA p 40 <;>
    simpa [lowerEarlyGeometry,lowerEarlyTerminalListGeometry,lowerEarlyList,h27,h34,h40,
    lowerEarlyTerminalTerminal,lowerEarlyTerminalCommon,lowerEarlyTerminalLast,
    lowerEarlyTerminalMiddle, lowerEarlyTerminalPrimary] using h
