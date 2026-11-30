-- Prove2me | Theorems.hex_45.hex_d5.Thm_WilliamsonShmoys_maximal_planar_triangulation_extension_edge_count__p2m_05082c6c_4384_41d5_8a7a_caf40d114b6e_a1
-- name    : WilliamsonShmoys.maximal_planar_triangulation_extension_edge_count__p2m_05082c6c_4384_41d5_8a7a_caf40d114b6e_a1
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-11-01T08:24:27.830125+00:00
-- url     : https://prove2.me/theorems/45d50b4e-6d4a-467b-aebf-b7e866192426
-- title:
--   Edge count of a triangulated planar extension
-- statement:
--   Any finite drawable simple graph on at least three vertices has a drawable simple supergraph on the same vertices with exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_triangulation_extension_edge_count__p2m_05082c6c_4384_41d5_8a7a_caf40d114b6e_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hn : 3 ≤ Fintype.card V) :
    ∃ (K : SimpleGraph V), ∃ (_ : DecidableRel K.Adj),
      WilliamsonShmoys.HasPlanarDrawingOn K ∧
      (∀ u v, H.Adj u v → K.Adj u v) ∧
      K.edgeFinset.card = 3 * Fintype.card V - 6 := by sorry
