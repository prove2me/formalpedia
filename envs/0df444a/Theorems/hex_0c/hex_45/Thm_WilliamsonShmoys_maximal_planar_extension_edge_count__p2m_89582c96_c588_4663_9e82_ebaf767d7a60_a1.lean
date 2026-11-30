-- Prove2me | Theorems.hex_0c.hex_45.Thm_WilliamsonShmoys_maximal_planar_extension_edge_count__p2m_89582c96_c588_4663_9e82_ebaf767d7a60_a1
-- name    : WilliamsonShmoys.maximal_planar_extension_edge_count__p2m_89582c96_c588_4663_9e82_ebaf767d7a60_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-31T21:09:11.053271+00:00
-- url     : https://prove2.me/theorems/0c45b479-8ae4-466e-b4e0-c546b42868e7
-- title:
--   Edge count of a maximal drawable graph
-- statement:
--   A drawable graph on at least three vertices that has no drawable proper supergraph on the same vertex type has exactly 3|V|−6 edges. The geometric proof obligation is to show maximality forces a triangulation, including connectedness and the boundary cases with three vertices; Euler’s formula then yields the stated count. This removes the topological augmentation and counting argument from the parent while preserving its exact vertex bound and equality.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_extension_edge_count__p2m_89582c96_c588_4663_9e82_ebaf767d7a60_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hL : HasPlanarDrawingOn L)
    (hcard : 3 ≤ Fintype.card V)
    (hmax : ∀ M : SimpleGraph V, L ≤ M → HasPlanarDrawingOn M → M ≤ L) :
    (letI : DecidableRel L.Adj := Classical.decRel L.Adj;
      3 * Fintype.card V - 6 = L.edgeFinset.card) := by sorry
