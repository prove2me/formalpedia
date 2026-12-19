-- Prove2me | Theorems.hex_0b.hex_5c.Thm_WilliamsonShmoys_planar_drawing_bridge_extension__p2m_977ef0e9_2b10_4ce9_abb8_e8741d8c6875_a1
-- name    : WilliamsonShmoys.planar_drawing_bridge_extension__p2m_977ef0e9_2b10_4ce9_abb8_e8741d8c6875_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-31T20:50:45.176376+00:00
-- url     : https://prove2.me/theorems/0b5c6abe-9063-498b-b66b-6e8d4f2b2880
-- title:
--   Extend a planar drawing by an edge between components
-- statement:
--   If two vertices lie in different connected components of a graph with a planar drawing, adding the edge between them yields a supergraph with a planar drawing and no other new edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_bridge_extension__p2m_977ef0e9_2b10_4ce9_abb8_e8741d8c6875_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (dG : DecidableRel G.Adj)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (u v : V) (hsep : ¬ G.Reachable u v) :
    ∃ H : SimpleGraph V,
      (∀ a b, H.Adj a b ↔
        G.Adj a b ∨ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) ∧
      WilliamsonShmoys.HasPlanarDrawingOn H := by
  sorry
