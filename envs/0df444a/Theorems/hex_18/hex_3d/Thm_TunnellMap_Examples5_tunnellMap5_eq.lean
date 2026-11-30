-- Prove2me | Theorems.hex_18.hex_3d.Thm_TunnellMap_Examples5_tunnellMap5_eq
-- name    : TunnellMap.Examples5.tunnellMap5_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:08:37.307141+00:00
-- url     : https://prove2.me/theorems/183de6b7-16f1-5619-8bd1-7a0a0419b446
-- title:
--   Examples5: tunnell Map5 eq
-- statement:
--   The map agrees with `paperTunnellMap` at `n = 5` as well.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples5.lean#L103-L106
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples5.lean#L103-L106

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples5

theorem TunnellMap.Examples5.tunnellMap5_eq (p : BRep 5) :
    tunnellMap5 p =
      paperTunnellMap odd5 pos5 (fintype_balance_of_nat_card balance5) p := by sorry
