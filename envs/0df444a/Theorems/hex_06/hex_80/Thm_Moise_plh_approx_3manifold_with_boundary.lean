-- Prove2me | Theorems.hex_06.hex_80.Thm_Moise_plh_approx_3manifold_with_boundary
-- name    : Moise.plh_approx_3manifold_with_boundary
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T17:18:17.623485+00:00
-- url     : https://prove2.me/theorems/0680c6f6-1123-5e04-9b4b-21f8557dd463
-- title:
--   PLH Approximation for Polyhedral 3-Manifolds with Boundary (Theorem 35.2)
-- statement:
--   If $L$ is a polyhedral $3$-manifold with boundary in a PL $3$-manifold $K_1$, $h : |L| \to |K_2|$ is a topological embedding into a PL $3$-manifold $K_2$, and $\varphi \gg 0$ on $|L|$, then there exists a PL homeomorphism $f : |L| \simeq_t |X|$ into $|K_2|$ that $\varphi$-approximates $h$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 35, Theorem 35.2, p. 254

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_5f.hex_8a.Def_Moise_Triangulation3D

namespace Moise

theorem plh_approx_3manifold_with_boundary {m₁ m₂ : ℕ}
    (K₁ : EuclideanComplex m₁) (K₂ : EuclideanComplex m₂)
    (hM₁ : IsTriangulatedManifold 3 K₁) (hM₁_nobd : manifoldBoundary 3 K₁.polyhedron = ∅)
    (hM₂ : IsTriangulatedManifold 3 K₂) (hM₂_nobd : manifoldBoundary 3 K₂.polyhedron = ∅)
    (L : EuclideanComplex m₁) (hL_sub : L.simplices ⊆ K₁.simplices)
    (hL_man : IsTriangulatedManifold 3 L)
    (h : L.polyhedron → K₂.polyhedron) (hh : Topology.IsEmbedding h)
    (φ : L.polyhedron → ℝ) (hφ : IsStronglyPositive φ) :
    ∃ (X : EuclideanComplex m₂),
      X.polyhedron ⊆ K₂.polyhedron ∧
      ∃ f : L.polyhedron ≃ₜ X.polyhedron,
        IsPLHomeomorph L X f ∧
        ∀ x : L.polyhedron, dist (h x).1 (f x).1 < φ x := by sorry

end Moise
