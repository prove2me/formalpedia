-- Prove2me | Theorems.hex_43.hex_aa.Thm_Moise_plh_approx_open_3manifold
-- name    : Moise.plh_approx_open_3manifold
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T17:21:07.516828+00:00
-- url     : https://prove2.me/theorems/43aadf9c-d91e-5067-9e8a-60cafa3be1fd
-- title:
--   PLH Approximation on Open Subsets of PL 3-Manifolds (Theorem 36.1)
-- statement:
--   Given an open embedding $h : U \to |K_2|$ on an open subset $U \subseteq |K_1|$ between boundaryless PL $3$-manifolds and $\varphi \gg 0$ on $U$, there exists a locally PL homeomorphism $f : U \simeq_t h(U)$ that $\varphi$-approximates $h$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 36, Theorem 36.1, p. 253

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_5f.hex_8a.Def_Moise_Triangulation3D

namespace Moise

theorem plh_approx_open_3manifold {m₁ m₂ : ℕ}
    (K₁ : EuclideanComplex m₁) (K₂ : EuclideanComplex m₂)
    (hM₁ : IsTriangulatedManifold 3 K₁) (hM₁_nobd : manifoldBoundary 3 K₁.polyhedron = ∅)
    (hM₂ : IsTriangulatedManifold 3 K₂) (hM₂_nobd : manifoldBoundary 3 K₂.polyhedron = ∅)
    (U : Set K₁.polyhedron) (hU_open : IsOpen U)
    (h : U → K₂.polyhedron) (hh : Topology.IsOpenEmbedding h)
    (φ : U → ℝ) (hφ : IsStronglyPositive φ) :
    ∃ (f : U ≃ₜ Set.range h),
      (∀ (K₁' L : EuclideanComplex m₁), K₁'.IsSubdivision K₁ → L.IsFinite →
        L.simplices ⊆ K₁'.simplices → L.polyhedron ⊆ Subtype.val '' U →
        ∃ (K₂' L' : EuclideanComplex m₂), K₂'.IsSubdivision K₂ ∧ L'.IsFinite ∧
          L'.simplices ⊆ K₂'.simplices ∧
          L'.polyhedron = Subtype.val '' (Subtype.val '' (f '' {u : U | u.1.1 ∈ L.polyhedron})) ∧
          ∃ (g : L.polyhedron ≃ₜ L'.polyhedron),
            IsPLHomeomorph L L' g ∧
            ∀ (x : L.polyhedron) (hx : x.1 ∈ K₁.polyhedron) (hxU : ⟨x.1, hx⟩ ∈ U),
              (g x).1 = (f ⟨⟨x.1, hx⟩, hxU⟩).1.1) ∧
      ∀ (u : U), dist (h u).1 (f u).1.1 < φ u := by sorry

end Moise
