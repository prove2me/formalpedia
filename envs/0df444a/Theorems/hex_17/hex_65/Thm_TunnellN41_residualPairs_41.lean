-- Prove2me | Theorems.hex_17.hex_65.Thm_TunnellN41_residualPairs_41
-- name    : TunnellN41.residualPairs_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:55:51.572708+00:00
-- url     : https://prove2.me/theorems/176534d8-5148-4d62-bb0c-525c8479ceb9
-- title:
--   Tunnell N41: residual Pairs 41
-- statement:
--   **Four canonical residual-orbit representative pairs at `n = 41`.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L182-L187
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L182-L187

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
import Theorems.hex_62.hex_78.Thm_TunnellMap_Examples41_residualPairs_41

set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.residualPairs_41 :
    (tunnellMap41 source1).1 = (4, 3, 0) ∧
      (tunnellMap41 source2).1 = (4, -3, 0) ∧
      (tunnellMap41 source3).1 = (0, -3, 1) ∧
      (tunnellMap41 source4).1 = (0, -3, -1) := by sorry
