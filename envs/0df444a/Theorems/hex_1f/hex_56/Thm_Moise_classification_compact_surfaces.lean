-- Prove2me | Theorems.hex_1f.hex_56.Thm_Moise_classification_compact_surfaces
-- name    : Moise.classification_compact_surfaces
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:04:17.949665+00:00
-- url     : https://prove2.me/theorems/1f56516a-2604-58a3-9658-3aab7ea92c7b
-- title:
--   Classification of compact connected 2-manifolds with boundary
-- statement:
--   Every compact, connected topological $2$-manifold $M$ with boundary is homeomorphic to a standard closed orientable or non-orientable surface with $b \ge 0$ pairwise disjoint open $2$-disks removed.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 21, Theorem 9 (p. 150) & Chapter 22, Theorem 4 (p. 161).

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_2e.hex_d8.Def_Moise_Surfaces

namespace Moise

theorem classification_compact_surfaces (M : Type) [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 2 M)
    (hcomp : CompactSpace M) (hconn : _root_.IsConnected (Set.univ : Set M)) :
    ∃ (S : Type) (_ : TopologicalSpace S) (b : ℕ)
      (D : Fin b → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → S),
      (∀ i, Topology.IsEmbedding (D i)) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (D i)) (Set.range (D j))) ∧
      ((∃ g : ℕ, IsOrientableClosedSurface g S) ∨
       (∃ k : ℕ, 1 ≤ k ∧ IsNonOrientableClosedSurface k S)) ∧
      Nonempty (M ≃ₜ PuncturedSpace S b D) := by sorry

end Moise
