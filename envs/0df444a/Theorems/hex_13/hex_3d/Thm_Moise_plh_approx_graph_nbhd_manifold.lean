-- Prove2me | Theorems.hex_13.hex_3d.Thm_Moise_plh_approx_graph_nbhd_manifold
-- name    : Moise.plh_approx_graph_nbhd_manifold
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T17:16:46.629092+00:00
-- url     : https://prove2.me/theorems/133d83a6-f4fd-5278-bd6e-e6a0f51bf75d
-- title:
--   PLH Approximation on Graph Neighborhoods in PL 3-Manifolds (Theorem 35.1)
-- statement:
--   Given a $1$-dimensional subcomplex $G \subseteq |K_1|$ in an open set $U \subseteq |K_1|$, an open embedding $h : U \to |K_2|$ between PL $3$-manifolds without boundary, and $\varphi \gg 0$ on $U$, there exist a triangulated $3$-manifold neighborhood $N$ of $|G|$ in $U$ and a PL homeomorphism $f : |N| \simeq_t |X|$ into $|K_2|$ such that $h(|G|) \subseteq \mathrm{Int}\,|X|$ and $f$ is a $\varphi$-approximation of $h$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 35, Theorem 35.1, p. 250

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_5f.hex_8a.Def_Moise_Triangulation3D

namespace Moise

theorem plh_approx_graph_nbhd_manifold {m₁ m₂ : ℕ}
    (K₁ : EuclideanComplex m₁) (K₂ : EuclideanComplex m₂)
    (hM₁ : IsTriangulatedManifold 3 K₁) (hM₁_nobd : manifoldBoundary 3 K₁.polyhedron = ∅)
    (hM₂ : IsTriangulatedManifold 3 K₂) (hM₂_nobd : manifoldBoundary 3 K₂.polyhedron = ∅)
    (G : EuclideanComplex m₁) (hG_sub : G.simplices ⊆ K₁.simplices)
    (hG_dim : ∀ σ ∈ G.simplices, σ.dim ≤ 1)
    (U : Set K₁.polyhedron) (hU_open : IsOpen U)
    (hGU : G.polyhedron ⊆ Subtype.val '' U)
    (h : U → K₂.polyhedron) (hh : Topology.IsOpenEmbedding h)
    (φ : U → ℝ) (hφ : IsStronglyPositive φ) :
    ∃ (N : EuclideanComplex m₁) (X : EuclideanComplex m₂),
      N.polyhedron ⊆ Subtype.val '' U ∧
      IsTriangulatedManifold 3 N ∧
      G.polyhedron ⊆ Subtype.val '' (interior (Subtype.val ⁻¹' N.polyhedron : Set K₁.polyhedron)) ∧
      X.polyhedron ⊆ K₂.polyhedron ∧
      ∃ f : N.polyhedron ≃ₜ X.polyhedron,
        IsPLHomeomorph N X f ∧
        (∀ (x : G.polyhedron) (hx : x.1 ∈ K₁.polyhedron) (hxU : ⟨x.1, hx⟩ ∈ U),
          h ⟨⟨x.1, hx⟩, hxU⟩ ∈ interior (Subtype.val ⁻¹' X.polyhedron : Set K₂.polyhedron)) ∧
        (∀ (x : N.polyhedron) (hx : x.1 ∈ K₁.polyhedron) (hxU : ⟨x.1, hx⟩ ∈ U),
          dist (h ⟨⟨x.1, hx⟩, hxU⟩).1 (f x).1 < φ ⟨⟨x.1, hx⟩, hxU⟩) := by sorry

end Moise
