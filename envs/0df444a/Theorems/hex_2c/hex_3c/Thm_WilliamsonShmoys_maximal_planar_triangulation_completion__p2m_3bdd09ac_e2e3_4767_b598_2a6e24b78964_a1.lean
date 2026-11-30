-- Prove2me | Theorems.hex_2c.hex_3c.Thm_WilliamsonShmoys_maximal_planar_triangulation_completion__p2m_3bdd09ac_e2e3_4767_b598_2a6e24b78964_a1
-- name    : WilliamsonShmoys.maximal_planar_triangulation_completion__p2m_3bdd09ac_e2e3_4767_b598_2a6e24b78964_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T05:15:28.636344+00:00
-- url     : https://prove2.me/theorems/2c3c6158-456c-482b-9c8f-03d7360d8952
-- title:
--   Planar triangulation completion on the same vertex set
-- statement:
--   Every finite simple graph on at least three vertices with a crossing-free drawing can be extended, on the same vertex set, to a planar graph with exactly 3n−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_triangulation_completion__p2m_3bdd09ac_e2e3_4767_b598_2a6e24b78964_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V) (hN : HasPlanarDrawingOn N)
    (hCard : 3 ≤ Fintype.card V) :
    ∃ K : SimpleGraph V, N ≤ K ∧ HasPlanarDrawingOn K ∧
      K.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
