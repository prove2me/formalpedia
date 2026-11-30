-- Prove2me | Theorems.hex_2d.hex_95.Thm_TunnellMap_Examples5_tunnellMap5_exactly_two
-- name    : TunnellMap.Examples5.tunnellMap5_exactly_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:08:05.332375+00:00
-- url     : https://prove2.me/theorems/2d95eb6e-c938-57bd-9e2f-cad39cd71610
-- title:
--   Examples5: tunnell Map5 exactly two
-- statement:
--   **The exactly-two theorem at `n = 5`**, instantiated from the manuscript
--   hypotheses alone.  Its content is vacuous because `ARep 5` is empty, which is
--   precisely the point: the statement and the map are still available.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples5.lean#L94-L100
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples5.lean#L94-L100

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples5

theorem TunnellMap.Examples5.tunnellMap5_exactly_two (a : ARep 5) :
    ∃ p₁ p₂,
      p₁ ≠ p₂ ∧
      tunnellMap5 p₁ = a ∧
      tunnellMap5 p₂ = a ∧
      ∀ p, tunnellMap5 p = a ↔ p = p₁ ∨ p = p₂ := by sorry
