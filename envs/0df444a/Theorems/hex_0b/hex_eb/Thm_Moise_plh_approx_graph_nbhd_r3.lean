-- Prove2me | Theorems.hex_0b.hex_eb.Thm_Moise_plh_approx_graph_nbhd_r3
-- name    : Moise.plh_approx_graph_nbhd_r3
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:44:05.385756+00:00
-- url     : https://prove2.me/theorems/0beb8497-4abb-5b39-ae6a-daacc13b7b49
-- title:
--   PLH Approximation for Regular Neighborhoods of Graphs in R^3 (Theorem 33.1)
-- statement:
--   Let $K$ be a connected finite $1$-complex without endpoints in $\mathbb{R}^3$, $U \supseteq |K|$ open, $h : U \to \mathbb{R}^3$ an open embedding, and $\varepsilon > 0$. Then there exist a finite triangulated $3$-manifold neighborhood $N$ of $|K|$ in $U$ and a PL homeomorphism $f : |N| \simeq_t |X|$ into $\mathbb{R}^3$ such that $|X|$ is a neighborhood of $h(|K|)$ and $d(h(x), f(x)) < \varepsilon$ for all $x \in |N|$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 33, Theorem 33.1, p. 228

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_c2.hex_fa.Def_Moise_PLApprox3D

namespace Moise

theorem plh_approx_graph_nbhd_r3 (K : EuclideanComplex 3)
    (hK : IsGraphWithoutEndpoints K) [ConnectedSpace K.polyhedron]
    (U : Set (EuclideanSpace ℝ (Fin 3))) (hU_open : IsOpen U) (hKU : K.polyhedron ⊆ U)
    (h : U → EuclideanSpace ℝ (Fin 3)) (hh : Topology.IsOpenEmbedding h)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (N X : EuclideanComplex 3) (hNU : N.polyhedron ⊆ U),
      N.IsFinite ∧ IsTriangulatedManifold 3 N ∧
      K.polyhedron ⊆ interior N.polyhedron ∧
      X.IsFinite ∧
      ∃ f : N.polyhedron ≃ₜ X.polyhedron,
        IsPLHomeomorph N X f ∧
        (Set.image (fun x : K.polyhedron => h ⟨x.1, hKU x.2⟩) Set.univ ⊆
          interior X.polyhedron) ∧
        ∀ x : N.polyhedron, dist (h ⟨x.1, hNU x.2⟩) (f x).1 < ε := by sorry

end Moise
