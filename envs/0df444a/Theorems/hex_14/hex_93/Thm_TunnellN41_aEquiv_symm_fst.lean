-- Prove2me | Theorems.hex_14.hex_93.Thm_TunnellN41_aEquiv_symm_fst
-- name    : TunnellN41.aEquiv_symm_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:10:17.144135+00:00
-- url     : https://prove2.me/theorems/1493f690-3a40-5157-90a3-47bd98f71a04
-- title:
--   Tunnell N41: a Equiv symm fst
-- statement:
--   The Tunnell N41 construction uses the a Equiv symm fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L52-L53
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L52-L53

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.aEquiv_symm_fst {n : ℤ} (Y : TunnellMap.ARep n) :
    ((aEquiv n).symm Y).1 = (Y.1.x, Y.1.y, Y.1.z) := by sorry
