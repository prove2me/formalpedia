-- Prove2me | Theorems.hex_37.hex_54.Thm_TunnellN41_fibre_direct_41
-- name    : TunnellN41.fibre_direct_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:05:25.178969+00:00
-- url     : https://prove2.me/theorems/37545a0b-eb0b-5812-84b3-f576e849a245
-- title:
--   Tunnell N41: fibre direct 41
-- statement:
--   **The complete fibre of the quarter-turn lane.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L206-L218
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L206-L218

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
import Theorems.hex_95.hex_89.Thm_TunnellMap_Examples41_fibre_direct_41

set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.fibre_direct_41 (p : BRep 41) :
    tunnellMap41 p = targetDirect ↔
      p = sourceDirectEven ∨ p = sourceDirectOdd := by sorry
