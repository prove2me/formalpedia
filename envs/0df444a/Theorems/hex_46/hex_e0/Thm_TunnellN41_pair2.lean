-- Prove2me | Theorems.hex_46.hex_e0.Thm_TunnellN41_pair2
-- name    : TunnellN41.pair2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:35.775765+00:00
-- url     : https://prove2.me/theorems/46e08392-9e76-5abd-ae52-1cf6e46666ca
-- title:
--   Tunnell N41: pair2
-- statement:
--   The Tunnell N41 construction uses the pair2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L160-L165
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L160-L165

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.pair2 : (tunnellMap41 source2).1 = (4, -3, 0) := by sorry
