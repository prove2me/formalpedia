-- Prove2me | Theorems.hex_41.hex_cb.Thm_WilliamsonShmoys_maximal_planar_supergraph_exists__p2m_950f72dd_6d17_4b3b_8f95_2c20bcaaa4d7_a2
-- name    : WilliamsonShmoys.maximal_planar_supergraph_exists__p2m_950f72dd_6d17_4b3b_8f95_2c20bcaaa4d7_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T18:40:44.115127+00:00
-- url     : https://prove2.me/theorems/41cb06b3-4262-4762-915d-1dc81fbd71b8
-- title:
--   Existence of an inclusion-maximal planar supergraph
-- statement:
--   Every drawable graph on a finite vertex type has a drawable supergraph on the same vertices that is maximal under edge inclusion among drawable supergraphs. Finiteness gives a direct route: maximize the edge count over the drawable supergraphs containing the original graph, then show a drawable strict extension would have more edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_supergraph_exists__p2m_950f72dd_6d17_4b3b_8f95_2c20bcaaa4d7_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) :
    ∃ H : SimpleGraph V,
      G ≤ H ∧
      WilliamsonShmoys.HasPlanarDrawingOn H ∧
      (∀ K : SimpleGraph V, H ≤ K →
        WilliamsonShmoys.HasPlanarDrawingOn K → K ≤ H) := by
  sorry
