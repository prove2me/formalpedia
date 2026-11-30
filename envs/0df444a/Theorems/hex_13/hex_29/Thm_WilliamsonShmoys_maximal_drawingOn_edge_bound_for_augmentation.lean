-- Prove2me | Theorems.hex_13.hex_29.Thm_WilliamsonShmoys_maximal_drawingOn_edge_bound_for_augmentation
-- name    : WilliamsonShmoys.maximal_drawingOn_edge_bound_for_augmentation
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T09:47:49.114065+00:00
-- url     : https://prove2.me/theorems/1329fa97-02ad-42f0-be98-d4febd8ab38b
-- title:
--   Edge bound for a maximal drawable graph
-- statement:
--   A drawable graph maximal among drawable supergraphs on the same vertex type, with at least three vertices, has at least 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_drawingOn_edge_bound_for_augmentation
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V) (hMdraw : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hCard : 3 ≤ Fintype.card V)
    (hMmax : ∀ N : SimpleGraph V, M ≤ N → WilliamsonShmoys.HasPlanarDrawingOn N → N = M) :
    3 * Fintype.card V ≤ M.edgeSet.ncard + 6 := by sorry
