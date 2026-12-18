-- Prove2me | Theorems.hex_3e.hex_88.Thm_Moise_cantor_space_homeomorph
-- name    : Moise.cantor_space_homeomorph
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:54:47.936408+00:00
-- url     : https://prove2.me/theorems/3e886d93-27d5-5683-ad52-afb9d7d36330
-- title:
--   Characterization of Cantor spaces
-- statement:
--   Any two nonempty, compact, metrizable, totally disconnected topological spaces $X$ and $Y$ without isolated points are homeomorphic.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 12, Theorem 8, p. 87.

import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Compactness.Compact

namespace Moise

theorem cantor_space_homeomorph (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] [CompactSpace X] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y]
    [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y)) :
    Nonempty (X ≃ₜ Y) := by sorry

end Moise
