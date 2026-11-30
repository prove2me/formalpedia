-- Prove2me | Theorems.hex_38.hex_a8.Thm_TunnellMap_Examples41_bEvenTriples_41
-- name    : TunnellMap.Examples41.bEvenTriples_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:29:26.382887+00:00
-- url     : https://prove2.me/theorems/38a82c16-8bb2-562f-864a-ad096ab62390
-- title:
--   Examples41: b Even Triples 41
-- statement:
--   The even part of the source enumeration: sixteen points.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L52-L57
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L52-L57

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.bEvenTriples_41 :
    bEvenTriples 41 =
      [⟨-4, -3, 0⟩, ⟨-4, 3, 0⟩, ⟨-2, -1, -2⟩, ⟨-2, -1, 2⟩, ⟨-2, 1, -2⟩, ⟨-2, 1, 2⟩,
       ⟨0, -3, -2⟩, ⟨0, -3, 2⟩, ⟨0, 3, -2⟩, ⟨0, 3, 2⟩, ⟨2, -1, -2⟩, ⟨2, -1, 2⟩,
       ⟨2, 1, -2⟩, ⟨2, 1, 2⟩, ⟨4, -3, 0⟩, ⟨4, 3, 0⟩] := by sorry
