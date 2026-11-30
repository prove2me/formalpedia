-- Prove2me | Theorems.hex_3a.hex_ae.Thm_maximal_planar_drawing_edge_count__p2m_c678df30_9cd8_4fa5_9888_0e5b50f2f715_a1
-- name    : maximal_planar_drawing_edge_count__p2m_c678df30_9cd8_4fa5_9888_0e5b50f2f715_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T15:31:30.110841+00:00
-- url     : https://prove2.me/theorems/3aaeb753-8214-46cb-ae23-34cf4eb39be4
-- title:
--   Count the edges of a maximal planar graph
-- statement:
--   A finite graph on at least three vertices that has a planar drawing and is maximal among planar supergraphs on the same vertices has exactly three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

theorem maximal_planar_drawing_edge_count__p2m_c678df30_9cd8_4fa5_9888_0e5b50f2f715_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) (dK : DecidableRel K.Adj)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hn : 3 <= Fintype.card V)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      K ≤ H → WilliamsonShmoys.HasPlanarDrawingOn H → H ≤ K) :
    letI : DecidableRel K.Adj := dK
    K.edgeFinset.card = 3 * Fintype.card V - 6 := by sorry
