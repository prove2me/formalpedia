-- Prove2me | Theorems.hex_34.hex_37.Thm_WilliamsonShmoys_planar_drawing_subgraph__p2m_a41ba058_0926_4932_8131_302826679a62_a1
-- name    : WilliamsonShmoys.planar_drawing_subgraph__p2m_a41ba058_0926_4932_8131_302826679a62_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T05:42:53.846694+00:00
-- url     : https://prove2.me/theorems/3437c90c-de96-42bd-9723-f14e27645f84
-- title:
--   Planar drawing inherited by subgraphs
-- statement:
--   If H has a crossing-free drawing on the given ordered vertex type and G is a subgraph of H, then G has such a drawing. Reuse H's vertex placement and edge arcs; the drawing conditions for G are restrictions of those already satisfied by H.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_subgraph__p2m_a41ba058_0926_4932_8131_302826679a62_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (G H : SimpleGraph V)
    (hGH : G ≤ H)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H) :
    WilliamsonShmoys.HasPlanarDrawingOn G := by sorry
