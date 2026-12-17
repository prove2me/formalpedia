-- Prove2me | Theorems.hex_10.hex_ae.Thm_Moise_classification_closed_surfaces
-- name    : Moise.classification_closed_surfaces
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:00:07.045632+00:00
-- url     : https://prove2.me/theorems/10aeeaf7-1e57-51fe-9891-c90ad09fabd7
-- title:
--   Classification of closed connected 2-manifolds
-- statement:
--   Every compact, connected topological $2$-manifold $M$ without boundary is homeomorphic to either a standard closed orientable surface of genus $g \ge 0$ or a standard closed non-orientable surface of crosscap number $k \ge 1$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 22, Theorem 4, p. 161.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_2e.hex_d8.Def_Moise_Surfaces

namespace Moise

theorem classification_closed_surfaces (M : Type) [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 2 M)
    (hcomp : CompactSpace M) (hconn : _root_.IsConnected (Set.univ : Set M))
    (hbdry : manifoldBoundary 2 M = ∅) :
    (∃ g : ℕ, IsOrientableClosedSurface g M) ∨
    (∃ k : ℕ, 1 ≤ k ∧ IsNonOrientableClosedSurface k M) := by sorry

end Moise
