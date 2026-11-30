-- Prove2me | Theorems.hex_21.hex_ea.Thm_TunnellMap_Examples41_tunnellMapTotal41_exactly_two
-- name    : TunnellMap.Examples41.tunnellMapTotal41_exactly_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:05:40.260385+00:00
-- url     : https://prove2.me/theorems/21eab867-5c3d-50d3-803a-4f661d53716b
-- title:
--   Examples41: tunnell Map Total41 exactly two
-- statement:
--   **Exactly two preimages at `n = 41`, without a fallback.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L41-L47
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L41-L47

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA

theorem TunnellMap.Examples41.tunnellMapTotal41_exactly_two (a : ARep 41) :
    ∃ p₁ p₂,
      p₁ ≠ p₂ ∧
      tunnellMapTotal41 p₁ = a ∧
      tunnellMapTotal41 p₂ = a ∧
      ∀ p, tunnellMapTotal41 p = a ↔ p = p₁ ∨ p = p₂ := by sorry
