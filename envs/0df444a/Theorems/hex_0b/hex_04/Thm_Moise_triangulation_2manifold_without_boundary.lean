-- Prove2me | Theorems.hex_0b.hex_04.Thm_Moise_triangulation_2manifold_without_boundary
-- name    : Moise.triangulation_2manifold_without_boundary
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T18:46:16.357067+00:00
-- url     : https://prove2.me/theorems/0b040ba2-ed3a-5059-9833-3f3cd856e8d9
-- title:
--   Triangulation of topological 2-manifolds without boundary
-- statement:
--   Every topological $2$-manifold $M$ without boundary admits a triangulation by a Euclidean complex $K$ in $\mathbb{R}^5$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 8 (The triangulation theorem for 2-manifolds).

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem triangulation_2manifold_without_boundary (M : Type*) [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 2 M) (hbdry : manifoldBoundary 2 M = ∅) :
    ∃ K : EuclideanComplex 5, Nonempty (K.polyhedron ≃ₜ M) := by sorry

end Moise
