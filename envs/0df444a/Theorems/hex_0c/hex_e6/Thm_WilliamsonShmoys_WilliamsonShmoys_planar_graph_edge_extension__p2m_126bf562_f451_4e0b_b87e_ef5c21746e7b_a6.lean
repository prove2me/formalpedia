-- Prove2me | Theorems.hex_0c.hex_e6.Thm_WilliamsonShmoys_WilliamsonShmoys_planar_graph_edge_extension__p2m_126bf562_f451_4e0b_b87e_ef5c21746e7b_a6
-- name    : WilliamsonShmoys.WilliamsonShmoys_planar_graph_edge_extension__p2m_126bf562_f451_4e0b_b87e_ef5c21746e7b_a6
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T07:27:34.470213+00:00
-- url     : https://prove2.me/theorems/0ce6e58c-926f-4660-b10f-ba8df60d96d0
-- title:
--   Strict planar edge extension below the maximal count
-- statement:
--   If a drawable finite simple graph on at least three vertices has fewer than 3|V|−6 edges, it has a drawable strict supergraph on the same vertex type.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false
open WilliamsonShmoys

theorem WilliamsonShmoys.WilliamsonShmoys_planar_graph_edge_extension__p2m_126bf562_f451_4e0b_b87e_ef5c21746e7b_a6
    {V : Type} [Fintype V] [LinearOrder V]
    (P : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hP : HasPlanarDrawingOn P)
    (hlt : (letI : DecidableRel P.Adj := Classical.decRel P.Adj;
      P.edgeFinset.card + 6 < 3 * Fintype.card V)) :
    ∃ Q : SimpleGraph V, P ≤ Q ∧ ¬ Q ≤ P ∧ HasPlanarDrawingOn Q := by sorry
