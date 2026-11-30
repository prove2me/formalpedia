-- Prove2me | Theorems.hex_16.hex_4b.Thm_TunnellMap_Examples41_balance_41
-- name    : TunnellMap.Examples41.balance_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:25:29.767764+00:00
-- url     : https://prove2.me/theorems/164b0915-69e2-539f-befc-67804dab6aaa
-- title:
--   Examples41: balance 41
-- statement:
--   **The cardinality balance at `n = 41`:** `|B₄₁| = 2 |A₄₁|`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L46-L47
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L46-L47

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.balance_41 : Fintype.card (BRep 41) = 2 * Fintype.card (ARep 41) := by sorry
