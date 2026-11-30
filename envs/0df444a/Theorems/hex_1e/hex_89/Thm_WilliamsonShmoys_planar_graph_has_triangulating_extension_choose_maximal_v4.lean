-- Prove2me | Theorems.hex_1e.hex_89.Thm_WilliamsonShmoys_planar_graph_has_triangulating_extension_choose_maximal_v4
-- name    : WilliamsonShmoys.planar_graph_has_triangulating_extension_choose_maximal_v4
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T19:19:55.157987+00:00
-- url     : https://prove2.me/theorems/1e896f4a-e0d8-4bcf-adff-af0b1ccee162
-- title:
--   A drawable supergraph with maximum edge count exists
-- statement:
--   Every drawable finite graph is contained in a drawable supergraph whose edge count is maximal among its drawable supergraphs on the same vertices.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_graph_has_triangulating_extension_choose_maximal_v4
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) (hK : WilliamsonShmoys.HasPlanarDrawingOn K) :
    ∃ L : SimpleGraph V,
      K ≤ L ∧ WilliamsonShmoys.HasPlanarDrawingOn L ∧
        ∀ M : SimpleGraph V, L ≤ M → WilliamsonShmoys.HasPlanarDrawingOn M →
          M.edgeSet.ncard ≤ L.edgeSet.ncard := by sorry
