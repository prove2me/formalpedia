-- Prove2me | Theorems.hex_15.hex_d0.Thm_TunnellMap_Examples41_aDirectTriples_41
-- name    : TunnellMap.Examples41.aDirectTriples_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:19:24.461189+00:00
-- url     : https://prove2.me/theorems/15d0bd20-75d5-508f-8d7b-c5483ba28857
-- title:
--   Examples41: a Direct Triples 41
-- statement:
--   **The direct target subset:** the eight targets the quarter-turn branch
--   occupies.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L84-L88
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L84-L88

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.aDirectTriples_41 :
    aDirectTriples 41 =
      [⟨-2, -1, -1⟩, ⟨-2, -1, 1⟩, ⟨-2, 1, -1⟩, ⟨-2, 1, 1⟩,
       ⟨2, -1, -1⟩, ⟨2, -1, 1⟩, ⟨2, 1, -1⟩, ⟨2, 1, 1⟩] := by sorry
