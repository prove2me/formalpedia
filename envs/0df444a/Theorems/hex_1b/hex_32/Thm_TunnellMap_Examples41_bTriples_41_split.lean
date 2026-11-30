-- Prove2me | Theorems.hex_1b.hex_32.Thm_TunnellMap_Examples41_bTriples_41_split
-- name    : TunnellMap.Examples41.bTriples_41_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:17:58.962134+00:00
-- url     : https://prove2.me/theorems/1b32ecf0-ab46-5c56-b70f-492603ca55e8
-- title:
--   Examples41: b Triples 41 split
-- statement:
--   The three parts exhaust the source enumeration.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L76-L80
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L76-L80

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.bTriples_41_split :
    (bEvenTriples 41).length + (bDirectTriples 41).length +
      (bResidualTriples 41).length = Fintype.card (BRep 41) := by sorry
