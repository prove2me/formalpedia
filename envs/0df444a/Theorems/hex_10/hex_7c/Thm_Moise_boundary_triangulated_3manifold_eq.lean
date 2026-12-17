-- Prove2me | Theorems.hex_10.hex_7c.Thm_Moise_boundary_triangulated_3manifold_eq
-- name    : Moise.boundary_triangulated_3manifold_eq
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:26:20.751016+00:00
-- url     : https://prove2.me/theorems/107cc04f-6df9-598b-aec4-b1913e62f3ec
-- title:
--   Combinatorial Boundary Equals Manifold Boundary (Theorem 23.7)
-- statement:
--   If $K$ is a triangulated $3$-manifold with boundary, then $|\partial K| = \mathrm{Bd}\,|K|$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 23, Theorem 23.7, p. 167

import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem boundary_triangulated_3manifold_eq {m : ℕ} (K : EuclideanComplex m)
    (hM : IsTriangulatedManifold 3 K) :
    (⋃ τ ∈ combinatorialBoundary 3 K, τ.carrier) =
      Subtype.val '' manifoldBoundary 3 K.polyhedron := by sorry

end Moise
